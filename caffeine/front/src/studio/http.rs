use std::borrow::Cow;
use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::time::{Duration, Instant};

const HEAD_LIMIT: usize = 16 * 1024;
const BODY_LIMIT: usize = 6 * super::SOURCE_LIMIT + 128;
const TIMEOUT: Duration = Duration::from_secs(5);

pub(super) enum Request {
    Asset(String),
    Start,
    Session { source: String, suggest: bool },
}

pub(super) struct Response {
    status: u16,
    mime: &'static str,
    body: Cow<'static, str>,
}

impl Response {
    pub(super) fn asset(mime: &'static str, body: &'static str) -> Self {
        Self {
            status: 200,
            mime,
            body: Cow::Borrowed(body),
        }
    }

    pub(super) fn json(value: serde_json::Value) -> Self {
        Self {
            status: 200,
            mime: "application/json",
            body: Cow::Owned(value.to_string()),
        }
    }

    pub(super) fn error(status: u16, message: &'static str) -> Self {
        let mut response = Self::json(serde_json::json!({"error": message}));
        response.status = status;
        response
    }
}

struct Deadline<'a> {
    stream: &'a TcpStream,
    ends: Instant,
}

impl Read for Deadline<'_> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let remaining = self.ends.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        self.stream.set_read_timeout(Some(remaining))?;
        self.stream.read(buffer)
    }
}

struct Head {
    method: String,
    path: String,
    headers: BTreeMap<String, String>,
}

impl Head {
    fn get(&self, name: &str) -> Option<&str> {
        self.headers.get(name).map(String::as_str)
    }
}

fn invalid() -> Response {
    Response::error(400, "Malformed HTTP request.")
}

fn read_head(input: &mut impl BufRead) -> Result<Head, Response> {
    let mut bounded = input.take(HEAD_LIMIT as u64 + 1);
    let request_line = read_line(&mut bounded)?;
    let parts = request_line.split_ascii_whitespace().collect::<Vec<_>>();
    let [method, path, "HTTP/1.1"] = parts.as_slice() else {
        return Err(invalid());
    };
    let mut headers = BTreeMap::new();
    loop {
        let line = read_line(&mut bounded)?;
        if line.is_empty() {
            return Ok(Head {
                method: (*method).into(),
                path: (*path).into(),
                headers,
            });
        }
        let (name, value) = line.split_once(':').ok_or_else(invalid)?;
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-') {
            return Err(invalid());
        }
        let key = name.to_ascii_lowercase();
        if headers.insert(key, value.trim().to_owned()).is_some() {
            return Err(invalid());
        }
    }
}

fn read_line(input: &mut io::Take<&mut impl BufRead>) -> Result<String, Response> {
    let mut bytes = Vec::new();
    input.read_until(b'\n', &mut bytes).map_err(|_| invalid())?;
    if input.limit() == 0 {
        return Err(Response::error(413, "Request headers are too large."));
    }
    if !bytes.ends_with(b"\r\n") {
        return Err(invalid());
    }
    bytes.truncate(bytes.len() - 2);
    if bytes.iter().any(|&b| b < b' ' && b != b'\t' || b == 0x7f) {
        return Err(invalid());
    }
    String::from_utf8(bytes).map_err(|_| invalid())
}

fn accepted_post(head: &Head, host: &str, token: &str) -> Result<usize, Response> {
    if head.get("origin") != Some(&format!("http://{host}"))
        || head.get("x-caffeine-token") != Some(token)
    {
        return Err(Response::error(
            403,
            "Open the complete studio URL printed by Caffeine.",
        ));
    }
    if head.get("content-type") != Some("application/json") {
        return Err(Response::error(415, "Expected a JSON request."));
    }
    let length = head.get("content-length").ok_or_else(invalid)?;
    if length.is_empty() || !length.bytes().all(|b| b.is_ascii_digit()) {
        return Err(invalid());
    }
    let too_large = || Response::error(413, "The source is too large.");
    let length = length.parse::<usize>().map_err(|_| too_large())?;
    if length > BODY_LIMIT {
        return Err(too_large());
    }
    Ok(length)
}

fn route(head: Head, input: &mut impl Read, host: &str, token: &str) -> Result<Request, Response> {
    if head.get("host") != Some(host) {
        return Err(Response::error(
            403,
            "This studio accepts only its own loopback address.",
        ));
    }
    if head.get("transfer-encoding").is_some() || head.get("expect").is_some() {
        return Err(invalid());
    }
    if head.method == "GET" {
        return Ok(Request::Asset(head.path));
    }
    if head.method != "POST" {
        return Err(Response::error(405, "This method is unavailable."));
    }
    let length = accepted_post(&head, host, token)?;
    match head.path.as_str() {
        "/api/start" if length == 2 => {
            let mut body = [0_u8; 2];
            input.read_exact(&mut body).map_err(|_| invalid())?;
            if &body == b"{}" {
                Ok(Request::Start)
            } else {
                Err(invalid())
            }
        }
        "/api/session" => {
            let mut body = vec![0_u8; length];
            input.read_exact(&mut body).map_err(|_| invalid())?;
            let body = std::str::from_utf8(&body).map_err(|_| invalid())?;
            let (source, suggest) = super::session_request(body).ok_or_else(|| {
                Response::error(
                    400,
                    "Expected source of at most 1 MiB and a suggestion flag.",
                )
            })?;
            Ok(Request::Session { source, suggest })
        }
        _ => Err(Response::error(404, "Page not found.")),
    }
}

pub(super) fn request(stream: &TcpStream, host: &str, token: &str) -> Result<Request, Response> {
    let deadline = Deadline {
        stream,
        ends: Instant::now() + TIMEOUT,
    };
    let mut input = BufReader::new(deadline);
    let head = read_head(&mut input)?;
    route(head, &mut input, host, token)
}

pub(super) fn reply(stream: &mut TcpStream, response: Response) -> io::Result<()> {
    let reason = match response.status {
        200 => "OK",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        413 => "Payload Too Large",
        415 => "Unsupported Media Type",
        _ => "Error",
    };
    stream.set_write_timeout(Some(TIMEOUT))?;
    write!(
        stream,
        "HTTP/1.1 {} {reason}\r\nContent-Type: {}; charset=utf-8\r\n\
        Content-Length: {}\r\nConnection: close\r\nCache-Control: no-store\r\n\
        Cross-Origin-Resource-Policy: same-origin\r\nX-Content-Type-Options: nosniff\r\n\
        Referrer-Policy: no-referrer\r\nContent-Security-Policy: default-src 'none'; \
        script-src 'self'; style-src 'self'; connect-src 'self'; frame-ancestors 'none'; \
        base-uri 'none'; form-action 'none'\r\n\r\n",
        response.status,
        response.mime,
        response.body.len(),
    )?;
    stream.write_all(response.body.as_bytes())?;
    stream.flush()
}

#[cfg(test)]
mod tests;
