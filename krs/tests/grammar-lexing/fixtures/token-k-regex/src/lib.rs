//! `Name`'s regex is spelled like K's own `#LowerId` token, which K declares
//! at `prec(2)`, at the default `prec`. Each token production keeps its own
//! `prec` (kk:t429-token-two-prec-int-syntax), so the text is valid K and
//! means what it says: the k-rust route lexes `call foo`'s `foo` as a `Name`,
//! and the rule `call_foo` fires. The Java K routes refuse it before kompile
//! (`krs::capability::unavailable`, `KTokenRegexOtherPrecedence`): K
//! 7.1.337's kompile keys a regex token by its text and reports inconsistent
//! token precedence.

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

k::rules! {
    for Stmt;
    use StmtSyntax::*;

    call_foo: Call(k::lexeme!(Name, "foo")) => Done();
}
