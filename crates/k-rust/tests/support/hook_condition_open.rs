//! A text whose one hook equation's pair with the hook's written meaning stays
//! `hook-condition-open` from the load to the run, with the contrasts that differ only in what
//! the condition is or in one more sentence (k-rust-a8's question 2 of 2026-12-03, lane
//! HOOKTICKET).
//!
//! `lo` is hooked `INT.min`, whose written meaning is two conditional equations
//! (`confluence/hooks.rs`): `lo(X, Y) = X requires X <Int Y` and `lo(X, Y) = Y requires
//! X >=Int Y`. The text writes `lo(X, Y) = X requires X *Int X <=Int X *Int Y`, `*Int` hooked
//! `INT.mul`. Its pair with the meaning's first equation reaches `X` on both sides and joins. Its
//! pair with the second overlaps at every `X, Y` and reaches `X` against `Y` under
//! `X *Int X <=Int X *Int Y` and `X >=Int Y`. That conjunction holds at every `X = Y`, so it is
//! not refuted, and it fails at `X = 1, Y = 0`, so it does not hold on every instance: it is
//! open. The join compares the normal forms `X` and `Y`, two variables, and an equality of them
//! is read only where the conditions write one or force one by bounds between their terms; the
//! condition's two products are terms the bounds relate to each other and to nothing else, so no
//! `X = Y` is forced, and the pair is neither joined nor refuted
//! (`UnjoinedReason::ConditionOpen`). Whether the equation holds is a question about products,
//! which the check leaves open, and the equation is in fact false of the hook at `X = -1,
//! Y = -2`: `1 <=Int 2` holds and the lesser is `-2`, not `-1`. So the text has no model, and
//! finals reported from it would be supported by nothing: the refusal is what the text needs.
//! (A condition whose truth the bounds read, `hi(X, Y) ==Int Y` with `hi` hooked `INT.max`, is
//! decided: the range facts of `max` force `X = Y` there and the pair joins.)
//!
//! In the contrast [`joined_text`] the condition is the meaning's own `X <Int Y`: the pair with
//! the first equation joins as before, and the one with the second is refuted (`X <Int Y` and
//! `X >=Int Y` hold together at no integers), so the equation is decided true of the hook.
//! [`no_model_text`] adds to [`open_text`] the sentence `or(B, true) = B` at a symbol hooked
//! `BOOL.or`, false of the hook at `B = false` (kk:t340-hook-eq-values), so that text has no model.
//!
//! Each text's start is [`START`], which steps to `c(lo(3, 5))`, and its module [`MODULE`].

/// The module of each text.
pub const MODULE: &str = "HOOKOPEN";

/// The start of each text: `go`.
pub const START: &str = "Lblgo{}()\n";

/// `X *Int X <=Int X *Int Y`, the condition the joiner leaves open.
const OPEN_CONDITION: &str =
    r"Lblle{}(Lblmul{}(VarX:SortInt{}, VarX:SortInt{}), Lblmul{}(VarX:SortInt{}, VarY:SortInt{}))";

/// `X <Int Y`, the meaning's own condition.
const JOINED_CONDITION: &str = r"Lbllt{}(VarX:SortInt{}, VarY:SortInt{})";

/// The text whose `lo` equation's pair with the meaning stays open (module documentation).
pub fn open_text() -> String {
    text(OPEN_CONDITION, "")
}

/// The text with the meaning's own condition in the equation, every pair joined or refuted.
pub fn joined_text() -> String {
    text(JOINED_CONDITION, "")
}

/// [`joined_text`] with the sentences `extra` added.
#[allow(dead_code)]
pub fn joined_text_with(extra: &str) -> String {
    text(JOINED_CONDITION, extra)
}

/// [`open_text`] with a sentence false of `BOOL.or` added.
pub fn no_model_text() -> String {
    text(OPEN_CONDITION, NO_MODEL_SENTENCE)
}

/// `or` hooked `BOOL.or` and its sentence `or(B, true) = B`, c1840's.
const NO_MODEL_SENTENCE: &str = r#"  hooked-symbol Lblor{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}(), hook{}("BOOL.or"), functional{}()]
  axiom{R} \implies{R} (\and{R} (\top{R}(), \and{R} (\in{SortBool{}, R} (X0:SortBool{}, VarB:SortBool{}), \and{R} (\in{SortBool{}, R} (X1:SortBool{}, \dv{SortBool{}}("true")), \top{R}()))), \equals{SortBool{}, R} (Lblor{}(X0:SortBool{}, X1:SortBool{}), \and{SortBool{}} (VarB:SortBool{}, \top{SortBool{}}()))) []
"#;

/// The text whose `lo` equation requires the Boolean `condition` over `VarX, VarY` true, with
/// the sentences `extra` added.
fn text(condition: &str, extra: &str) -> String {
    format!(
        r#"[]
module HOOKOPEN
  sort SortS{{}} []
  hooked-sort SortInt{{}} [hook{{}}("INT.Int")]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool")]
  symbol Lblgo{{}}() : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  symbol Lblc{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}(), injective{{}}()]
  hooked-symbol Lbllo{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}(), hook{{}}("INT.min"), functional{{}}()]
  hooked-symbol Lblmul{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}(), hook{{}}("INT.mul"), functional{{}}()]
  hooked-symbol Lblle{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), hook{{}}("INT.le"), functional{{}}()]
  hooked-symbol Lbllt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), hook{{}}("INT.lt"), functional{{}}()]
  hooked-symbol Lblge{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}} [function{{}}(), total{{}}(), hook{{}}("INT.ge"), functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblgo{{}}())) [functional{{}}()]
  axiom{{R}} \exists{{R}} (Val:SortS{{}}, \equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblc{{}}(K0:SortInt{{}}))) [functional{{}}()]
  axiom{{}} \not{{SortS{{}}}} (\and{{SortS{{}}}} (Lblgo{{}}(), Lblc{{}}(X0:SortInt{{}}))) []
  axiom{{R}} \implies{{R}} (\and{{R}} (\equals{{SortBool{{}}, R}} ({condition}, \dv{{SortBool{{}}}}("true")), \and{{R}} (\in{{SortInt{{}}, R}} (X0:SortInt{{}}, VarX:SortInt{{}}), \and{{R}} (\in{{SortInt{{}}, R}} (X1:SortInt{{}}, VarY:SortInt{{}}), \top{{R}}()))), \equals{{SortInt{{}}, R}} (Lbllo{{}}(X0:SortInt{{}}, X1:SortInt{{}}), \and{{SortInt{{}}}} (VarX:SortInt{{}}, \top{{SortInt{{}}}}()))) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lblgo{{}}(), Lblc{{}}(Lbllo{{}}(\dv{{SortInt{{}}}}("3"), \dv{{SortInt{{}}}}("5")))) []
{extra}endmodule []
"#
    )
}
