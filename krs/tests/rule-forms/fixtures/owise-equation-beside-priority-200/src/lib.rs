//! An equation at priority 200 beside an `owise` equation of its function:
//! K gives `owise` the number 200, so neither is tried first
//! (kk:t248-owise-beside-prio200), and the two give `Grade(90)` different
//! values, which the overlap check of one priority refuses.

use k::Term;
use k::builtin::{Int, KSequence, int};

k::sorts! {
    Letter: k::KItem;
}

#[k::constructors(sort = Letter, result = k::KResult)]
#[k::precedence((A, F))]
#[rustfmt::skip]
pub enum Grades {
    #[k::syntax("letterA")] A(),
    #[k::syntax("letterF")] F(),
}

#[k::function(total, sort = Letter, syntax = "grade({percentile})")]
pub struct Grade {
    pub percentile: Term<Int>,
}

#[k::configuration]
pub struct Machine {
    #[k::cell]
    pub k: KSequence,
}

impl Machine {
    #[k::init]
    pub fn init(pgm: Letter) -> Self {
        Self { k: k::k![pgm] }
    }
}

#[k::requires(int::ge(percentile, 90))]
#[k::equation(priority = 200)]
fn grade_a(k::term![Grade(percentile)]: Term<Letter>) -> Term<Letter> {
    k::term![Grades::A()]
}

#[k::equation(owise)]
fn grade_f(k::term![Grade(_)]: Term<Letter>) -> Term<Letter> {
    k::term![Grades::F()]
}
