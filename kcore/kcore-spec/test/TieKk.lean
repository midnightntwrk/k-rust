/-
  Layer 1 of the tie (C14) on kore.k's text as kompile wrote it
  (`examples/ref-kk/RefKk/definition.kore`, user module `KORE`, 915 sentences), on the literals
  `kore` and `defn`. Nothing here reads `Parse.parse` or `emit`. Run from the package root: `lake env lean test/TieKk.lean`.

  - `userAxioms_eq`: the constants `U.axN` are the user module's 915 axioms, in text order.
  - `account`: the class lists partition the 915 sentences; `account_sizes` their counts;
    `account_classes`: the classes are the tie's (`tieClasses`, each with its direction).
  - `account_absent`, `absent_closed`: the no-direction class holds exactly the sentences that
    apply a symbol Γ lacks, so every sentence outside it applies Γ's symbols only.
  - `absent_proj_below`: the 33 no-direction sentences that are equations of a projection
    `project:X` are of sorts X that are K, KItem or below KItem in Γ (`GenEqs.projBelowB`).

  In files of their own, on the same literals: `attrs_agree` (test/TieKkAttrs.lean, by its
  conjuncts), `sig_origin` (test/TieKkSig.lean, by ranges of the signature's items), and the
  classes of layer 2: the function equations (test/TieKkFns.lean), the rules
  (test/TieKkRules.lean), the constructor sentences (test/TieKkCons.lean) and no junk
  (test/TieKkNoJunk.lean).
-/
import KcoreSpec

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace KCore.TieKk

open KCore ML Faithful KoreAML

kore_term kore from "examples/ref-kk/RefKk/definition.kore"
definition_of defn from "examples/ref-kk/RefKk/definition.kore"
user_axioms U from "examples/ref-kk/RefKk/definition.kore" module "KORE"

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

/-- The axioms of the user module, in text order. -/
noncomputable def userAxioms : List AxiomDecl := kore.axiomDecls.filter (·.module == "KORE")

theorem userAxioms_eq : userAxioms = U.all := by kernel_rfl
-- kk/tie-data.py: BEGIN length
theorem userAxioms_length : U.all.length = 915 := by decide +kernel
-- kk/tie-data.py: END length

/-- `tr s`: the item `Theory.ofDefinition kore` holds for the sentence. -/
noncomputable def trS (ad : AxiomDecl) : Item := trAxiom kore.symbolDecls kore.aliasNames ad

/-! ## The account -/

/-- Per class of the tie (`tieClasses`), the indices (`AxiomDecl.index`) of its sentences:
- function equation: the equations of the definition's functions and of the sort predicates;
- rewrite rule: the 11 rules;
- constructor functional, subsort, injectivity, distinctness, no junk: the constructor sentences;
- function functional: the `functional` sentence of a function of the definition;
- hooked functional: the `functional` sentence of a symbol Γ states by its graph;
- collection law: associativity and the two units of `_List_`, `_Map_`, `_Set_`;
- library: an equation or a lemma of the builtin library over symbols Γ has;
- set idempotence: the `idem` sentence of `_Set_`;
- set-variable lemma: the definedness lemmas of `%Int`, `/Int`, `>>Int`, `<<Int`, `modInt`
  (domains.md 1392 to 1396) and kompile's `#Ceil(@K0 |-> @K1 @Rest)`, over set variables;
- no direction: a sentence that applies a symbol Γ does not have (301, `ite{Sort}`'s `functional`
  sentence, 583, which applies `ite{Int}`, and 733, 734, `ite{K}`'s equations, among them: a symbol
  with sort parameters is one symbol at each instance, and Γ applies its `ite`, `kIte`, at no sort
  argument). A class gives the direction between Γ and the sentence, which for these is none, since
  no symbol of Γ, its parameters among them, is an instance of `ite` (`noIte`): no item of Γ states
  anything of the head, and H gives it no value. The class is not what the text owes. 733 and 734
  state `ite{K}`'s value at each Bool, and 301 only that it is total, so they constrain the
  instances alone. 583 is `findChar`'s equation: with `ite{Int}` eliminated, what it states of
  Γ's symbols is a value of `findChar` at its silent points, owed as the condition
  `Semantics.findCharEq` on H (`libSentences`). -/
-- kk/tie-data.py: BEGIN classes
def classes : List (String × List Nat) :=
  [("function equation", [510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524,
      525, 526, 527, 528, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544,
      545, 546, 547, 548, 549, 550, 551, 552, 553, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565,
      566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 585, 586,
      587, 588, 589, 590, 591, 592, 593, 594, 595, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607,
      608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626,
      627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 640, 641, 642, 643, 644, 645, 646, 647, 648,
      649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667,
      668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686,
      687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705,
      706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724,
      725, 726, 727, 728, 729, 730, 731, 732, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745,
      746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764,
      765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 782, 783, 784, 785,
      786, 787, 788, 789, 790, 791, 792, 793, 794, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806,
      807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 851, 852, 853, 854, 860, 861, 862, 863, 866,
      868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886,
      887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905,
      906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917]),
   ("rewrite rule", [438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448]),
   ("priority equation", []),
   ("constructor functional", [39, 41, 43, 47, 49, 52, 54, 56, 58, 60, 62, 79, 124, 139, 153, 156, 158,
      170, 182, 193, 195, 205, 211, 213, 220, 229, 237, 241, 243, 247, 254, 257, 264, 302, 308, 313,
      316, 318, 322, 325, 326, 327, 328, 329, 331, 333, 334, 336, 343, 351, 353, 357, 361, 363, 366,
      367, 370, 374, 376]),
   ("subsort", [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
      27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]),
   ("injectivity", [57, 59, 61, 63, 80, 125, 140, 154, 157, 171, 183, 194, 196, 212, 214, 221, 230, 242,
      244, 248, 258, 303, 309, 317, 323, 335, 337, 344, 352, 354, 362, 364, 368, 371, 375, 377]),
   ("distinctness", [40, 42, 44, 48, 50, 53, 55, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136,
      137, 138, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 155, 159, 160, 161, 162,
      163, 164, 165, 166, 167, 168, 169, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185,
      186, 187, 188, 189, 190, 191, 192, 197, 198, 199, 200, 201, 202, 203, 204, 206, 207, 208, 209,
      215, 216, 217, 218, 219, 222, 223, 224, 225, 226, 227, 228, 231, 232, 233, 234, 235, 236, 238,
      239, 240, 245, 249, 250, 251, 252, 253, 255, 256, 259, 260, 261, 262, 265, 304, 305, 306, 310,
      311, 314, 315, 319, 324, 330, 338, 339, 340, 341, 345, 346, 347, 355, 356, 365, 372]),
   ("no junk", [379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395,
      396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408]),
   ("function functional", [267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281,
      282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300]),
   ("hooked functional", [45, 46, 51, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 81, 83, 84, 85,
      86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 102, 110, 111, 112, 113, 114, 115, 116, 117,
      118, 120, 122, 123, 210, 246, 266, 307, 312, 320, 321, 332, 342, 348, 349, 350, 358, 359, 360, 369]),
   ("collection law", [99, 100, 101, 103, 104, 105, 106, 108, 109]),
   ("library", [414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430,
      431, 432, 433, 434, 435, 436, 437, 449, 450, 451, 452, 453, 455, 456, 457, 458, 459, 460, 461,
      462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480,
      481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 492, 493, 494, 495, 496, 497, 498, 499, 500,
      501, 502, 503, 504, 505, 506, 507, 508, 509, 529, 554, 555, 584, 596, 780, 781, 795, 796, 850,
      855, 856, 857, 858, 859, 864, 865, 867]),
   ("set idempotence", [107]),
   ("set-variable lemma", [409, 410, 411, 412, 413, 918]),
   ("function law", []),
   ("open generator law", []),
   ("open generator functional", []),
   ("parameter functional", []),
   ("parameter lemma", []),
   ("user lemma", []),
   ("user lemma at values", []),
   ("no direction", [65, 73, 78, 82, 119, 121, 263, 301, 373, 378, 454, 491, 583, 597, 637, 638, 639,
      733, 734, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833,
      834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849])]
-- kk/tie-data.py: END classes

/-- The indices of a class. -/
def classOf (n : String) : List Nat := (classes.filter (·.1 == n)).flatMap (·.2)

-- kk/tie-data.py: BEGIN indices
/-- The sentences' indices are 4 to 918. -/
theorem indices_eq : U.all.map (·.index) = List.range' 4 915 := by decide +kernel
-- kk/tie-data.py: END indices

/-- **The account**: the class lists partition the user module's sentences. Their concatenation is
a permutation of the sentences' indices, which are distinct, so each sentence is in one class and
in it once. -/
theorem account : (classes.flatMap (·.2)).isPerm (userAxioms.map (·.index)) = true ∧
    (userAxioms.map (·.index)).Nodup := by
  rw [userAxioms_eq]
  exact ⟨by rw [indices_eq]; decide +kernel, by rw [indices_eq]; exact List.nodup_range'⟩

/-- The class sizes. -/
-- kk/tie-data.py: BEGIN sizes
theorem account_sizes : classes.map (fun cl => (cl.1, cl.2.length)) =
    [("function equation", 350), ("rewrite rule", 11), ("priority equation", 0), ("constructor functional", 59), ("subsort", 35), ("injectivity", 36), ("distinctness", 130), ("no junk", 30), ("function functional", 34), ("hooked functional", 61), ("collection law", 9), ("library", 101), ("set idempotence", 1), ("set-variable lemma", 6), ("function law", 0), ("open generator law", 0), ("open generator functional", 0), ("parameter functional", 0), ("parameter lemma", 0), ("user lemma", 0), ("user lemma at values", 0), ("no direction", 52)] := by
  decide +kernel
-- kk/tie-data.py: END sizes

/-- The classes are the tie's (`tieClasses`, which gives each its direction), in its order. -/
theorem account_classes : classes.map (·.1) = tieClasses.map (·.1) := by decide +kernel

/-- The symbol `k` of Γ has no name `instDecode?` reads as an instance of `ite`. -/
noncomputable def plainName (k : CtorSig) : Bool := (instDecode? (c.symName k.name)).isNone

/-- No symbol of Γ has a name `instDecode?` reads as an instance of `ite`, so each is applied at its
name with no sort argument (`gammaHasHead_eq_plain`). In parts of 50 symbols, each one kernel
decision: `instDecode?` reads a name as its characters, and one decision over every name exceeds
12 GiB. -/
-- kk/tie-data.py: BEGIN noIte
theorem noIte₁ : ((kernelSyms c).take 50).all plainName = true := by decide +kernel
theorem noIte₂ : (((kernelSyms c).drop 50).take 50).all plainName = true := by decide +kernel
theorem noIte₃ : ((((kernelSyms c).drop 50).drop 50).take 50).all plainName = true := by decide +kernel
theorem noIte₄ : (((((kernelSyms c).drop 50).drop 50).drop 50).take 50).all plainName = true := by decide +kernel
theorem noIte₅ : ((((((kernelSyms c).drop 50).drop 50).drop 50).drop 50).take 50).all plainName = true := by decide +kernel
theorem noIte₆ : (((((((kernelSyms c).drop 50).drop 50).drop 50).drop 50).drop 50).take 50).all plainName = true := by decide +kernel
theorem noIte₇ : (((((((kernelSyms c).drop 50).drop 50).drop 50).drop 50).drop 50).drop 50).all plainName = true := by decide +kernel
theorem noIte : (kernelSyms c).all plainName = true :=
  all_of_take_drop_heads _ _ 50 noIte₁
    (all_of_take_drop_heads _ _ 50 noIte₂
    (all_of_take_drop_heads _ _ 50 noIte₃
    (all_of_take_drop_heads _ _ 50 noIte₄
    (all_of_take_drop_heads _ _ 50 noIte₅
    (all_of_take_drop_heads _ _ 50 noIte₆
    noIte₇)))))
-- kk/tie-data.py: END noIte

/-- `account_absent`'s test at one sentence, at Γ's heads read plainly (`gammaHasHead_eq_plain`).
It is decided in parts of 200 sentences, each one kernel decision (`absent_all`): one decision over
every sentence exceeds 12 GiB. -/
noncomputable def absentOK (ad : AxiomDecl) : Bool :=
  (classOf "no direction").contains ad.index != (appHeadsOf ad.ax.pattern).all (gammaHasHeadPlain c)

-- kk/tie-data.py: BEGIN absent
theorem absent_0 : ((U.all.drop 0).take 200).all absentOK = true := by decide +kernel
theorem absent_200 : ((U.all.drop 200).take 200).all absentOK = true := by decide +kernel
theorem absent_400 : ((U.all.drop 400).take 200).all absentOK = true := by decide +kernel
theorem absent_600 : ((U.all.drop 600).take 200).all absentOK = true := by decide +kernel
theorem absent_800 : (U.all.drop 800).all absentOK = true := by decide +kernel

theorem absent_all : U.all.all absentOK = true :=
  tieAll_whole (p := absentOK) <|
    tieAll_range (a := 0) (n := 200) absent_0 <|
    tieAll_range (a := 200) (n := 200) absent_200 <|
    tieAll_range (a := 400) (n := 200) absent_400 <|
    tieAll_range (a := 600) (n := 200) absent_600 <|
    absent_800
-- kk/tie-data.py: END absent

/-- **A sentence outside the no-direction class applies only symbols Γ has**, each a head with its
sort arguments (`appHeadsOf`) among Γ's (`gammaHeads`), and each sentence of that class applies one
Γ lacks. -/
theorem account_absent : userAxioms.all (fun ad =>
    (classOf "no direction").contains ad.index != (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  rw [userAxioms_eq, gammaHasHead_eq_plain (c := c) noIte]; exact absent_all

/-- **The no-direction class is closed**: every sentence outside it applies only symbols Γ has,
so no sentence with a direction applies a symbol Γ lacks. -/
theorem absent_closed :
    (userAxioms.filter (fun ad => !(classOf "no direction").contains ad.index)).all
      (fun ad => (appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true :=
  tieAbsent_of_account userAxioms _ _ account_absent

/-- The sentences of the no-direction class that are equations of a projection `project:X` (their
left side applies `Lblproject'Coln'X`), each with X. -/
-- kk/tie-data.py: BEGIN absentProj
def absentProj : List (Nat × String) :=
  [(817, "Bind"), (818, "Bool"), (819, "Clauses"), (820, "Def"), (821, "Float"), (822, "Fns"),
   (823, "GeneratedCounterCell"), (824, "GeneratedCounterCellOpt"), (825, "GeneratedTopCell"),
   (826, "GeneratedTopCellFragment"), (827, "Int"), (828, "K"), (829, "KCell"), (830, "KCellOpt"),
   (831, "KItem"), (832, "Kind"), (833, "List"), (834, "Look"), (835, "Map"), (836, "Ms"), (837, "Pgm"),
   (838, "Pr"), (839, "Prio"), (840, "Res"), (841, "Rules"), (842, "Set"), (843, "State"),
   (844, "Step"), (845, "String"), (846, "Subs"), (847, "Term"), (848, "Ts"), (849, "Why")]
-- kk/tie-data.py: END absentProj

/-- Each sort of `absentProj` is K, KItem or a sort below KItem of Γ, with K and KItem
constructor sorts. -/
theorem absent_proj_below_c : absentProj.all (fun p => GenEqs.projBelowB c p.2) = true := by
  decide +kernel

/-- **The projections the no-direction class defines are of sorts below KItem**: `absentProj` is
the list of the no-direction sentences whose left side applies a symbol `Lblproject'Coln'X`, each
with that X, and each such X is K, KItem or a sort below KItem of Γ, with K and KItem constructor
sorts (`GenEqs.projBelowB`). So the pattern each of these equations is at is functional and
injective on X in every model of Γ (`GenEqs.projSel_fun`, `GenEqs.projSel_inj`): what the
equation states of the pattern's symbols, Γ entails. -/
theorem absent_proj_below (H : HookParams) :
    (userAxioms.filter (fun ad => (classOf "no direction").contains ad.index &&
        ((AttrsAgree.eqnHead ad.ax.pattern).getD "").startsWith "Lblproject'Coln'")).map
      (fun ad => (ad.index, AttrsAgree.eqnHead ad.ax.pattern)) =
      absentProj.map (fun p => (p.1, some ("Lblproject'Coln'" ++ p.2))) ∧
    absentProj.all (fun p => GenEqs.projBelowB (cH H) p.2) = true :=
  ⟨by rw [userAxioms_eq]; decide +kernel, absent_proj_below_c⟩

end KCore.TieKk

#print axioms KCore.TieKk.userAxioms_eq
#print axioms KCore.TieKk.account
#print axioms KCore.TieKk.account_sizes
#print axioms KCore.TieKk.account_classes
#print axioms KCore.TieKk.absent_closed
#print axioms KCore.TieKk.absent_proj_below_c
#print axioms KCore.TieKk.absent_proj_below
