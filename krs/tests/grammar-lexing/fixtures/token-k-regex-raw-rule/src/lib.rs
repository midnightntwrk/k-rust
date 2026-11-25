//! `token-k-regex`'s grammar with a `raw_k!` rule that writes a `Name` as
//! bare text. K's rule parser has K's own `#LowerId` (`prec(2)`) in view
//! beside `Name`'s regex, spelled alike at the default `prec`. Each token
//! production keeps its own `prec` and the higher one takes every text both
//! match (kk:t429-token-two-prec-int-syntax), so `bar` in the rule is a
//! `#LowerId` and `Name`'s production yields no token there: the rule does
//! not parse. A program has no `#LowerId` in view, so `call bar` is a `Name`
//! there (`token-k-regex`).

use k::KItem;
use k::builtin::KSequence;

k::sorts! {
    Stmt: KItem;
    impl KItem for Name;
}

#[k::token(regex = r"[a-z][a-zA-Z0-9]*")]
pub struct Name(pub String);

#[k::constructors(sort = Stmt, result = k::KResult)]
#[k::precedence((Call, Done))]
pub enum StmtSyntax {
    #[k::syntax("call {target}")]
    Call { target: Name },
    #[k::syntax("done")]
    Done(),
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Stmt) -> Self {
        Self { k: k::k![pgm] }
    }
}

k::raw_k!(r#"rule <k> call bar => done ... </k> [label(raw-bar)]"#);
