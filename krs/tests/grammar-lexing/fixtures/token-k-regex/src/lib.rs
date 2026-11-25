//! `Name`'s regex is the text of K's own `#LowerId` token, which K declares
//! at `prec(2)`. At the default `prec` the text is valid K and k-rust accepts
//! it, but K 7.1.337's kompile keys a regex token by its text and reports
//! inconsistent token precedence, so KRS refuses it.

use k::KItem;
use k::builtin::KSequence;

k::sorts! {
    Stmt: KItem;
    impl KItem for Name;
}

#[k::token(regex = r"[a-z][a-zA-Z0-9]*")]
pub struct Name(pub String);

#[k::constructors(sort = Stmt, result = k::KResult)]
#[k::precedence((Call))]
pub enum StmtSyntax {
    #[k::syntax("call {target}")]
    Call { target: Name },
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
