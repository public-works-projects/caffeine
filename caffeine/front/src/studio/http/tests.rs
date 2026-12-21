use super::*;

const HOST: &str = "127.0.0.1:41906";
const CAPABILITY: &str = "a-local-test-token";

fn req(method: &str, path: &str, headers: &str, body: &str) -> Result<Request, Response> {
    let bytes = format!("{method} {path} HTTP/1.1\r\n{headers}\r\n{body}");
    let mut input = bytes.as_bytes();
    let head = read_head(&mut input)?;
    route(head, &mut input, HOST, CAPABILITY)
}

fn post(origin: &str, token: &str, body: &str) -> String {
    format!(
        "Host: {HOST}\r\nOrigin: {origin}\r\nX-Caffeine-Token: {token}\r\n\
        Content-Type: application/json\r\nContent-Length: {}\r\n",
        body.len(),
    )
}

fn status(result: Result<Request, Response>) -> u16 {
    match result {
        Ok(_) => 200,
        Err(response) => response.status,
    }
}

#[test]
fn loopback_asset_and_authorized_session() {
    assert!(matches!(
        req("GET", "/", &format!("Host: {HOST}\r\n"), ""),
        Ok(Request::Asset(path)) if path == "/"
    ));
    let source = "theorem t { show true close }";
    let body = serde_json::json!({"source": source, "suggest": true}).to_string();
    let headers = post(&format!("http://{HOST}"), CAPABILITY, &body);
    assert!(matches!(
        req("POST", "/api/session", &headers, &body),
        Ok(Request::Session { source: parsed, suggest: true }) if parsed == source
    ));
}

#[test]
fn an_origin_host_or_token_mismatch_blocks_private_state() {
    let origin = format!("http://{HOST}");
    for headers in [
        post("http://other.example", CAPABILITY, "{}"),
        post(&origin, "wrong", "{}"),
        post(&origin, CAPABILITY, "{}").replace(&format!("Host: {HOST}"), "Host: other.example"),
        post(&origin, CAPABILITY, "{}").replace("Origin: ", "X-Other: "),
    ] {
        assert_eq!(status(req("POST", "/api/start", &headers, "{}")), 403);
    }
}

#[test]
fn enforces_json_and_framing_bounds() {
    let headers = post(&format!("http://{HOST}"), CAPABILITY, "{}");
    let wrong_type = headers.replace("application/json", "text/plain");
    let too_large = headers.replace("Length: 2", &format!("Length: {}", BODY_LIMIT + 1));
    let duplicate = format!("{headers}Content-Length: 2\r\n");
    let chunked = format!("{headers}Transfer-Encoding: chunked\r\n");
    for (headers, expected) in [
        (wrong_type, 415),
        (too_large, 413),
        (duplicate, 400),
        (chunked, 400),
    ] {
        assert_eq!(
            status(req("POST", "/api/session", &headers, "{}")),
            expected
        );
    }
    assert_eq!(status(req("POST", "/api/session", &headers, "{")), 400);
    assert_eq!(status(req("POST", "/api/session", &headers, "{}")), 400);
    let over_head = format!("Host: {HOST}\r\nX-Long: {}\r\n", "x".repeat(HEAD_LIMIT));
    assert_eq!(status(req("GET", "/", &over_head, "")), 413);
}
