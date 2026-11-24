// Equations of the text's own for three symbols whose values hooks give, each false of those values:
// X +Int 1 => X (INT.add); MyListItem(0) => .MyList, on a sort of the text hooked to LIST.List; and
// (5 => 6) : _, where `:` is a macro for ListItem(I) L, so that the rule is ListItem(5) _ =>
// ListItem(6) _, a rule of LIST's concatenation.
module T340-HOOK-EQ-VALUES
  imports INT
  imports BOOL
  imports LIST
  syntax MyList [hook(LIST.List)]
  syntax MyList ::= MyList MyList     [left, function, total, hook(LIST.concat), symbol(_MyList_), assoc, unit(.MyList), element(MyListItem)]
  syntax MyList ::= ".MyList"         [function, total, hook(LIST.unit), symbol(.MyList)]
  syntax MyList ::= MyListItem(KItem) [function, total, hook(LIST.element), symbol(MyListItem)]
  syntax List ::= Int ":" List [macro]
  rule I : L => ListItem(I) L
  rule X +Int 1 => X
  rule MyListItem(0) => .MyList
  rule (5 => 6) : _
endmodule
