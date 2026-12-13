//@ check-pass
#![deny(warnings)]
#![deny(dead_code)]
#![deny(clippy::all)]
#![deny(clippy::allow_attributes)]

mod inner {
    use renamed_krs as k;
    use renamed_krs::builtin::{Bool, Int, KSequence, int};
    use renamed_krs::configuration::{Cell, KCell};

    k::sorts! {
        Expr;
        Val: Expr + k::KResult;
        impl Val for Int, Bool;
    }

    #[k::sort(alias = PubManual)]
    pub trait PubManualSort {}
    pub type PubManual = k::Term<dyn PubManualSort>;

    #[k::sort(alias = PrivManual)]
    trait PrivManualSort {}
    type PrivManual = k::Term<dyn PrivManualSort>;

    #[k::token(regex = r"[a-z]+")]
    pub struct PubToken(pub String);

    #[k::token(regex = r"[A-Z]+")]
    struct PrivToken(String);

    #[k::token(regex = r"\$[a-z]+")]
    pub type PubTokenAlias = k::builtin::Id;

    #[k::token(regex = r"@[a-z]+")]
    type PrivTokenAlias = k::builtin::Id;

    #[k::subsort(sort = PubManual)]
    impl PubManualSort for PubToken {}

    #[k::subsort(sort = PrivManual)]
    impl PrivManualSort for PrivToken {}

    #[k::constructors(sort = Expr, result = k::KResult)]
    #[k::precedence((Neg) > left (Add))]
    pub enum PubOps {
        #[k::syntax("-{value}")]
        #[k::strict]
        Neg { value: Expr },
        #[k::syntax("{lhs} + {rhs}")]
        #[k::seqstrict]
        Add { lhs: Expr, rhs: Expr },
    }

    #[k::constructors(sort = Expr, result = k::KResult)]
    #[k::precedence((Step, Halt))]
    enum PrivOps {
        #[k::syntax("step({value})")]
        Step { value: Expr },
        #[k::syntax("halt")]
        #[k::end(finished)]
        Halt(),
    }

    #[k::constructor(sort = Expr, syntax = "pub_wrap({inner})")]
    pub struct PubWrap {
        pub inner: k::Term<Int>,
    }

    #[k::constructor(sort = Expr, syntax = "priv_wrap({inner})")]
    struct PrivWrap {
        inner: k::Term<Int>,
    }

    #[k::constructor(sort = Expr, syntax = "pub_stop({code})", internal)]
    #[k::end(refused)]
    pub struct PubStop {
        pub code: k::Term<Int>,
    }

    #[k::function(total, internal, sort = Int)]
    pub struct PubInc {
        pub value: k::Term<Int>,
    }

    #[k::function(total, sort = Int)]
    struct PrivDec {
        value: k::Term<Int>,
    }

    #[k::function(total, internal)]
    pub fn PubDouble(value: k::Term<Int>) -> k::Term<Int> {
        int::add(value, value)
    }

    #[k::function(total)]
    fn PrivTriple(value: k::Term<Int>) -> k::Term<Int> {
        int::mul(value, 3)
    }

    #[k::function(partial, internal)]
    pub fn PubBodiless(value: k::Term<Int>) -> k::Term<Int>;

    #[k::function(partial)]
    fn PrivBodiless(value: k::Term<Int>) -> k::Term<Int>;

    #[k::syntax_list(separator = ",")]
    pub enum PubInts {
        Cons { head: Int, tail: PubInts },
        Nil(),
    }

    #[k::syntax_list(separator = ";")]
    enum PrivInts {
        Cons { head: Int, tail: PrivInts },
        Nil(),
    }

    #[k::cell]
    pub struct PubState {
        pub count: Cell<Int>,
    }

    #[k::cell]
    struct PrivState {
        count: Cell<Int>,
    }

    #[k::configuration]
    pub struct PubMachine {
        pub k: KCell<KSequence>,
        pub state: PubState,
    }

    impl PubMachine {
        #[k::init]
        pub fn init(pgm: Expr) -> Self {
            Self {
                k: KCell::new(k::k![pgm]),
                state: PubState {
                    count: Cell::new(0),
                },
            }
        }
    }

    #[k::configuration]
    struct PrivMachine {
        #[k::cell]
        k: KSequence,
        #[k::cell]
        count: Int,
    }

    impl PrivMachine {
        #[k::init]
        fn init(pgm: Expr) -> Self {
            Self {
                k: k::k![pgm],
                count: 0,
            }
        }
    }

    #[k::constant]
    pub const PUB_LIMIT: Int = 10;

    #[k::constant]
    const PRIV_LIMIT: Int = 20;

    #[k::end(finished)]
    pub fn pub_finished(
        k::cells! { k: KCell(PrivOps::Halt(), _rest @ ..), .. }: PubMachine,
    ) {}

    #[k::end(refused)]
    fn priv_refused(
        code: k::Term<Int>,
        k::cells! { k: KCell(PubStop { code }, _rest @ ..), .. }: PrivMachine,
    ) -> k::Term<Int> {
        code
    }

    #[k::rule]
    pub fn pub_rule(k::term![PubWrap { inner }]: k::Term<Expr>) -> k::Term<Expr> {
        inner
    }

    #[k::rule]
    fn priv_rule(k::term![PrivWrap { inner }]: k::Term<Expr>) -> k::Term<Expr> {
        inner
    }

    #[k::equation]
    pub fn pub_inc(k::term![PubInc(value)]: k::Term<Int>) -> k::Term<Int> {
        int::add(value, 1)
    }

    #[k::equation]
    fn priv_dec(k::term![PrivDec(value)]: k::Term<Int>) -> k::Term<Int> {
        int::sub(value, 1)
    }

    k::rules! {
        for Expr;
        use PubOps::*;

        eval_neg: Neg { value } => int::sub(0, value);
        eval_add: Add { lhs, rhs } => int::add(lhs, rhs);
    }
}

fn main() {}
