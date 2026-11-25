use renamed_krs as k;

#[k::token(terminal = "main", prec = 1)] //~ ERROR `prec` is for regex tokens only: a terminal that writes no `prec` is taken ahead of every regex token of its length (kk:t432-literal-before-regex)
pub struct Name(pub String);

fn main() {}
