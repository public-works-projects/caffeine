mod http;

use self::http::{Request, Response};
use serde_json::{Value, json};
use std::fs::File;
use std::io::{self, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};

const TWICE: &str = include_str!("../../examples/v1/twice.open.caf");
const ADJUNCTION: &str = include_str!("../../examples/v1/adjunction.open.caf");
const AGREEMENT: &str = include_str!("../../examples/v1/evalAgree.open.caf");

const CLIENT_LIMIT: usize = 8;
const SOURCE_LIMIT: usize = 1024 * 1024;

struct Studio {
    initial: String,
    host: String,
    token: String,
    active: AtomicUsize,
    suggesting: AtomicBool,
}

pub fn serve(initial: &str) -> Result<(), String> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).map_err(message)?;
    let host = listener.local_addr().map_err(message)?.to_string();
    let studio = Arc::new(Studio {
        initial: if initial.is_empty() { TWICE } else { initial }.to_owned(),
        host,
        token: token().map_err(message)?,
        active: AtomicUsize::new(0),
        suggesting: AtomicBool::new(false),
    });
    println!(
        "Caffeine studio at http://{}/#{}",
        studio.host, studio.token
    );
    io::stdout().flush().map_err(message)?;
    for client in listener.incoming() {
        let client = client.map_err(message)?;
        studio.accept(client);
    }
    Ok(())
}

impl Studio {
    fn accept(self: &Arc<Self>, mut client: TcpStream) {
        if self
            .active
            .try_update(Ordering::AcqRel, Ordering::Relaxed, |count| {
                (count < CLIENT_LIMIT).then_some(count + 1)
            })
            .is_err()
        {
            return;
        }
        let studio = self.clone();
        let result = std::thread::Builder::new().spawn(move || {
            let _lease = ClientLease(&studio.active);
            let response = match http::request(&client, &studio.host, &studio.token) {
                Ok(request) => studio.respond(request),
                Err(response) => response,
            };
            let _ = http::reply(&mut client, response);
        });
        if result.is_err() {
            self.active.fetch_sub(1, Ordering::AcqRel);
        }
    }

    fn respond(&self, request: Request) -> Response {
        match request {
            Request::Asset(path) => asset(&path),
            Request::Start => Response::json(json!({
                "source": self.initial,
                "examples": {
                    "twice": TWICE,
                    "adjunction": ADJUNCTION,
                    "evalAgree": AGREEMENT,
                },
            })),
            Request::Session { source, suggest } => self.session(&source, suggest),
        }
    }

    fn session(&self, source: &str, suggest: bool) -> Response {
        let _lease = if suggest {
            if self.suggesting.swap(true, Ordering::AcqRel) {
                return Response::error(
                    409,
                    "A suggestion is already running. Try again when it finishes.",
                );
            }
            Some(SuggestionLease(&self.suggesting))
        } else {
            None
        };
        match crate::session::run(source, suggest) {
            Ok(value) => Response::json(value),
            Err(error) => Response::json(json!({"error": error})),
        }
    }
}

struct ClientLease<'a>(&'a AtomicUsize);

impl Drop for ClientLease<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

struct SuggestionLease<'a>(&'a AtomicBool);

impl Drop for SuggestionLease<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

fn token() -> io::Result<String> {
    let mut bytes = [0_u8; 24];
    File::open("/dev/urandom")?.read_exact(&mut bytes)?;
    Ok(bytes.iter().map(|b| format!("{b:02x}")).collect())
}

fn message(error: io::Error) -> String {
    error.to_string()
}

fn asset(path: &str) -> Response {
    let (mime, body) = match path {
        "/" => ("text/html", include_str!("studio/index.html")),
        "/style.css" => ("text/css", include_str!("studio/style.css")),
        "/app.js" => ("text/javascript", include_str!("studio/app.js")),
        "/editor.js" => ("text/javascript", include_str!("studio/editor.js")),
        "/views.js" => ("text/javascript", include_str!("studio/views.js")),
        "/details.js" => ("text/javascript", include_str!("studio/details.js")),
        "/elements.js" => ("text/javascript", include_str!("studio/elements.js")),
        "/history.js" => ("text/javascript", include_str!("studio/history.js")),
        "/proposal.js" => ("text/javascript", include_str!("studio/proposal.js")),
        _ => return Response::error(404, "Page not found."),
    };
    Response::asset(mime, body)
}

fn session_request(body: &str) -> Option<(String, bool)> {
    let data: Value = serde_json::from_str(body).ok()?;
    let source = data.get("source")?.as_str()?;
    if source.len() > SOURCE_LIMIT {
        return None;
    }
    let suggest = data.get("suggest")?.as_bool()?;
    Some((source.to_owned(), suggest))
}
