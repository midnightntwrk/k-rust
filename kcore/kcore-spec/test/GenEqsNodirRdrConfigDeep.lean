/-
  The no-direction sentences of rdr-config-deep.kompile.kore, all 273 of the class of its tie
  (`test/TieRdrConfigDeep.lean`, `classes`), in one model of the theory, for every interpretation H
  of the parameters: the equations that define a generated symbol (the cell initializers, the
  counter's getter, the sorts' projections), the counter initializer's `functional` axiom, and the
  `functional` axioms of the hooked map functions `_-Map_` (539), `_<=Map_` (540) and `updateMap`
  (834), which no read sentence applies. Run from the package root:
  `lake env lean -j1 test/GenEqsNodirRdrConfigDeep.lean`.

  The text is the construct fixture rdr-config-deep, a configuration of 63 nested cells around
  `<k> $PGM:K </k>`, by K 7.1.337's kompile. Its user module is read as the account reads it
  (`consumedWith`, `Account.lean`): the kernel checks the equation field of the six segments
  used by the model at the context of the whole module. Comparing the entire `Scan` for
  segment 12 exhausts the 12 GiB scope even though the kernel checks that its equation field is empty.
  The model reads the listed
  equations from the scan's blocks that hold exactly the listed equations (`eqsN`, a sublist of
  `S.eqs`: `eqsN_sub`); the names `E` that `envOf` gives (computed, not checked here) are data for
  the checks (`nodSentEqB` reads them), and the instance holds whatever names they read.

  The sentences are named by index (`AxiomDecl.index`, the text's axiom numbers): `eqIdx` the
  equations (as `Parse.scanEqn` reads each), `funIdx` the constants' `functional` axioms
  (`GenEqs.nodFunctional?`), `funAtIdx` and `funValIdx` the hooked map functions' `functional`
  axioms (`GenEqs.nodFunctionalAt?`). They are the no-direction class of the tie (`listed_class`),
  each applies a symbol Γ lacks (`listed_absent`), and `sents` are the user module's axioms of
  these indices (`sents_eq`).

  Nothing here writes a right side, a value or a `G` by hand but the value of `_<=Map_`. The model
  is the arm's (`GenEqs.model_with_inits_arm`): `G` read from the equations along the cell tree
  (`GenEqs.armG`), the getter and the projections by `GenEqs.armBase`. The names are the tree's
  initializers bottom up (`order`, the presentation's: `order_eq`) and the listed equations' other
  symbols, each borne by no symbol of the semantics (`GenEqs.nodLackedB`), so that no premise of the
  theory names it. The text states nothing of the hooked map functions but that they are
  `functional`, and Γ lacks them: the model gives `_-Map_` and `updateMap` their first argument
  (a map) and `_<=Map_` the value `false` (`GenEqs.nod_instance_funv_lacked`). The sorts of each
  right side are read from the text (`GenEqs.nodTy`, `nodR`) and checked (`nodOrderB`), and each
  listed equation is one of the shapes `GenEqs.nod_eqB` takes (`nodSentEqB`): so each holds at every
  list of values of its variables' sorts (`GenEqs.NodEqn`). The checks read no interpretation, so
  they are decided once on the data and the model is had for every H
  (`GenEqs.nod_instance_funv_lacked_withHooks`), with `FnHyp` under every H as the tie has it
  (`fnHypH`).

  The decisions read names by their codes where they compare them with Γ's symbols (`gSymCodes`,
  `KoreAML.Distinct.strCode`), read the names' sorts from a table checked once (`tbl_ok`,
  `GenEqs.nodR_eq_tbl`) rather than reading the tree below each name again, and are cut into blocks.
-/
import KcoreSpec.TieCmd
import KcoreSpec.GenEqsNodirFunLacked
import KcoreSpec.GenEqsNodirTbl
import KcoreSpec.GenEqsNodirChecks

set_option autoImplicit false
set_option maxRecDepth 1000000

open KCore KCore.Parse KCore.GenEqs

namespace GenEqsNodirRdrConfigDeep

kore_term kore from "f2-examples/rdr-config-deep.kompile.kore" cut [50, 100, 150, 200, 250, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 850, 900, 950, 1000, 1050, 1100, 1150, 1200, 1250, 1300, 1350, 1400, 1450, 1500, 1550, 1600, 1650, 1700, 1750, 1800, 1850, 1900, 1943, 1977, 2010, 2050, 2100, 2150, 2200, 2250, 2300, 2350, 2400, 2415, 2465, 2515, 2565, 2617]
parse_stages stage from "f2-examples/rdr-config-deep.kompile.kore" cut [50, 100, 150, 200, 250, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 850, 900, 950, 1000, 1050, 1100, 1150, 1200, 1250, 1300, 1350, 1400, 1450, 1500, 1550, 1600, 1650, 1700, 1750, 1800, 1850, 1900, 1943, 1977, 2010, 2050, 2100, 2150, 2200, 2250, 2300, 2350, 2400, 2415, 2465, 2515, 2565, 2617] scan_blocks [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  prod_blocks [] rule_blocks [] event_blocks [] clause_blocks []
definition_of defn from "f2-examples/rdr-config-deep.kompile.kore"
user_axioms U from "f2-examples/rdr-config-deep.kompile.kore" module "RDR-CONFIG-DEEP"

/-! ## The text and its scan, as the account reads them -/

/-- The user module: the text's last. -/
noncomputable abbrev m : Kore.Module := kore.modules.getLastD default
/-- The account's scan of the user module. -/
noncomputable abbrev S : Scan := scan m.sentences
/-- The names `envOf` gives, computed: data for the checks. -/
noncomputable abbrev E : Env := stage.env

theorem last_eq : kore.modules.getLast? = some m := by kernel_rfl

/-- The scan's equations of the sentences 1035 to 1101: the initializers' and the getter's. -/
noncomputable def eqsInit : List RawEqn := stage.scan39.eqs ++ stage.scan40.eqs
/-- The scan's equations of the sentences 1507 to 1708: the projections'. -/
noncomputable def eqsProj : List RawEqn := stage.scan50.eqs ++ stage.scan51.eqs ++ stage.scan52.eqs ++ stage.scan53.eqs
/-- The equations the model reads: the listed equations, as the account's scan reads them. -/
noncomputable def eqsN : List RawEqn := eqsInit ++ eqsProj

private def keepSeg (i : Nat) := [39, 40, 50, 51, 52, 53].contains i
private noncomputable def blockEqs (ss : List Kore.Sentence) := (scanWith (scanCtx m.sentences) ss).eqs

/-- **The equations the model reads are among the account's.** -/
theorem eqsN_sub : eqsN.Sublist S.eqs := by
  have sel : (kore.segs.zipIdx.filter (fun p => keepSeg p.2)).map Prod.fst =
      [kore.seg39, kore.seg40, kore.seg50, kore.seg51, kore.seg52, kore.seg53] := by kernel_rfl
  have h := selectedEqs_sublist kore.segs keepSeg
  rw [sel] at h
  change (blockEqs kore.seg39 ++ (blockEqs kore.seg40 ++ (blockEqs kore.seg50 ++
    (blockEqs kore.seg51 ++ (blockEqs kore.seg52 ++ (blockEqs kore.seg53 ++ [])))))).Sublist S.eqs at h
  rw [show blockEqs kore.seg39 = stage.scan39.eqs by kernel_rfl,
    show blockEqs kore.seg40 = stage.scan40.eqs by kernel_rfl,
    show blockEqs kore.seg50 = stage.scan50.eqs by kernel_rfl,
    show blockEqs kore.seg51 = stage.scan51.eqs by kernel_rfl,
    show blockEqs kore.seg52 = stage.scan52.eqs by kernel_rfl,
    show blockEqs kore.seg53 = stage.scan53.eqs by kernel_rfl, List.append_nil] at h
  simpa only [eqsN, eqsInit, eqsProj, List.append_assoc] using h

/-- The axioms of the user module, in text order. -/
theorem userAxioms_eq : kore.axiomDecls.filter (·.module == "RDR-CONFIG-DEEP") = U.all := by kernel_rfl

noncomputable abbrev c : Semantics := defn.sem
noncomputable abbrev cH (H : HookParams) : Semantics := c.withHooks H

set_option maxHeartbeats 1000000 in
theorem coreOK : c.coreOK = true := by decide_cheap

/-- No parameter of the definition is an open generator. -/
theorem noRaw : ∀ k ∈ c.params, k.raw = false := by decide +kernel

/-! ## `FnHyp` under every H, as the tie has it -/

def callOrder : List Nat := []

theorem term_named : c.rankObligations callOrder ++ c.decObligationsL = [] := by decide +kernel
theorem total_named : c.totalObligationsRP callOrder [] = [] := by decide +kernel
theorem agree_named : c.agreeObligationsI = [] := by decide +kernel
theorem match_named : c.matchObligationsL = ([] : List (Nat × Nat)) := by decide +kernel

theorem obl_nil (H : HookParams) : FnObligations (cH H) callOrder [] :=
  FnObligations.of_nil
    (by rw [Semantics.rankObligations_withHooks, Semantics.decObligationsL_withHooks]; exact term_named)
    ((Semantics.totalObligationsRP_withHooks _ H _ _).trans total_named)
    ((Det.Semantics.agreeObligationsI_withHooks _ H).trans agree_named)
    ((Det.Semantics.matchObligationsL_withHooks _ H).trans match_named)

theorem fnHypH (H : HookParams) : FnHyp (cH H) := fnHyp_withHooks coreOK (Semantics.rightHeld_of_valued (by decide +kernel)) H
  ParamsTotal.nil (obl_nil H)


/-! ## The listed sentences -/

/-- The initializers' and the getter's equations. -/
def eqIdxInit : List Nat := [1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101]
/-- The projections' equations. -/
def eqIdxProj : List Nat := [1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708]
/-- The equations: the initializers' and the getter's, then the projections'. -/
def eqIdx : List Nat := [1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708]
/-- The constant initializers' `functional` axioms. -/
def funIdx : List Nat := [558]
/-- The `functional` axioms of `_-Map_` and `updateMap`. -/
def funAtIdx : List Nat := [539, 834]
/-- The `functional` axiom of `_<=Map_`. -/
def funValIdx : List Nat := [540]
def listed : List Nat := [539, 540, 558, 834, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708]

/-- The no-direction class of the tie (`test/TieRdrConfigDeep.lean`, `classes`). -/
def nodirClass : List Nat := [539, 540, 558, 834, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708]

theorem listed_eq : listed.isPerm (eqIdx ++ funIdx ++ funAtIdx ++ funValIdx) = true := by decide +kernel

/-- **The listed sentences are the tie's no-direction class.** -/
theorem listed_class : listed = nodirClass := by decide +kernel

/-- The listed sentences of the user module, in text order. -/
noncomputable def sents : List KoreAML.AxiomDecl := [U.ax539, U.ax540, U.ax558, U.ax834, U.ax1035, U.ax1036, U.ax1037, U.ax1038, U.ax1039, U.ax1040, U.ax1041, U.ax1042, U.ax1043, U.ax1044, U.ax1045, U.ax1046, U.ax1047, U.ax1048, U.ax1049, U.ax1050, U.ax1051, U.ax1052, U.ax1053, U.ax1054, U.ax1055, U.ax1056, U.ax1057, U.ax1058, U.ax1059, U.ax1060, U.ax1061, U.ax1062, U.ax1063, U.ax1064, U.ax1065, U.ax1066, U.ax1067, U.ax1068, U.ax1069, U.ax1070, U.ax1071, U.ax1072, U.ax1073, U.ax1074, U.ax1075, U.ax1076, U.ax1077, U.ax1078, U.ax1079, U.ax1080, U.ax1081, U.ax1082, U.ax1083, U.ax1084, U.ax1085, U.ax1086, U.ax1087, U.ax1088, U.ax1089, U.ax1090, U.ax1091, U.ax1092, U.ax1093, U.ax1094, U.ax1095, U.ax1096, U.ax1097, U.ax1098, U.ax1099, U.ax1100, U.ax1101, U.ax1507, U.ax1508, U.ax1509, U.ax1510, U.ax1511, U.ax1512, U.ax1513, U.ax1514, U.ax1515, U.ax1516, U.ax1517, U.ax1518, U.ax1519, U.ax1520, U.ax1521, U.ax1522, U.ax1523, U.ax1524, U.ax1525, U.ax1526, U.ax1527, U.ax1528, U.ax1529, U.ax1530, U.ax1531, U.ax1532, U.ax1533, U.ax1534, U.ax1535, U.ax1536, U.ax1537, U.ax1538, U.ax1539, U.ax1540, U.ax1541, U.ax1542, U.ax1543, U.ax1544, U.ax1545, U.ax1546, U.ax1547, U.ax1548, U.ax1549, U.ax1550, U.ax1551, U.ax1552, U.ax1553, U.ax1554, U.ax1555, U.ax1556, U.ax1557, U.ax1558, U.ax1559, U.ax1560, U.ax1561, U.ax1562, U.ax1563, U.ax1564, U.ax1565, U.ax1566, U.ax1567, U.ax1568, U.ax1569, U.ax1570, U.ax1571, U.ax1572, U.ax1573, U.ax1574, U.ax1575, U.ax1576, U.ax1577, U.ax1578, U.ax1579, U.ax1580, U.ax1581, U.ax1582, U.ax1583, U.ax1584, U.ax1585, U.ax1586, U.ax1587, U.ax1588, U.ax1589, U.ax1590, U.ax1591, U.ax1592, U.ax1593, U.ax1594, U.ax1595, U.ax1596, U.ax1597, U.ax1598, U.ax1599, U.ax1600, U.ax1601, U.ax1602, U.ax1603, U.ax1604, U.ax1605, U.ax1606, U.ax1607, U.ax1608, U.ax1609, U.ax1610, U.ax1611, U.ax1612, U.ax1613, U.ax1614, U.ax1615, U.ax1616, U.ax1617, U.ax1618, U.ax1619, U.ax1620, U.ax1621, U.ax1622, U.ax1623, U.ax1624, U.ax1625, U.ax1626, U.ax1627, U.ax1628, U.ax1629, U.ax1630, U.ax1631, U.ax1632, U.ax1633, U.ax1634, U.ax1635, U.ax1636, U.ax1637, U.ax1638, U.ax1639, U.ax1640, U.ax1641, U.ax1642, U.ax1643, U.ax1644, U.ax1645, U.ax1646, U.ax1647, U.ax1648, U.ax1649, U.ax1650, U.ax1651, U.ax1652, U.ax1653, U.ax1654, U.ax1655, U.ax1656, U.ax1657, U.ax1658, U.ax1659, U.ax1660, U.ax1661, U.ax1662, U.ax1663, U.ax1664, U.ax1665, U.ax1666, U.ax1667, U.ax1668, U.ax1669, U.ax1670, U.ax1671, U.ax1672, U.ax1673, U.ax1674, U.ax1675, U.ax1676, U.ax1677, U.ax1678, U.ax1679, U.ax1680, U.ax1681, U.ax1682, U.ax1683, U.ax1684, U.ax1685, U.ax1686, U.ax1687, U.ax1688, U.ax1689, U.ax1690, U.ax1691, U.ax1692, U.ax1693, U.ax1694, U.ax1695, U.ax1696, U.ax1697, U.ax1698, U.ax1699, U.ax1700, U.ax1701, U.ax1702, U.ax1703, U.ax1704, U.ax1705, U.ax1706, U.ax1707, U.ax1708]

/-- The indices of the listed ranges. -/
def listedRange (i : Nat) : Bool := i == 539 || i == 540 || i == 558 || i == 834 || (1035 ≤ i && i ≤ 1101) ||
  (1507 ≤ i && i ≤ 1708)

/-- **`sents` are the user module's axioms of the listed indices.** -/
theorem sents_eq : U.all.filter (fun ad => listedRange ad.index) = sents := by kernel_rfl
theorem sents_idx : sents.map (·.index) = listed := by kernel_rfl


/-! ## Names by their codes -/

/-- The registry and definition supply the code at each symbol number. -/
noncomputable def gSymCodes : List Nat :=
  (Faithful.kernelSyms c).map fun k => (Faithful.symCodesCD c).getD k.name 1

theorem gSymCodes_eq : (Faithful.kernelSyms c).map
    (fun k => KoreAML.Distinct.strCode (c.symName k.name)) = gSymCodes :=
  Faithful.symCodesOf_regCD c

/-- The decoder needs to inspect only symbols whose name code contains an opening brace. -/
private theorem noInstanceCandidates : Faithful.instIdxCD c = [] := by decide +kernel

private theorem decodedHeads :
    ((Faithful.kernelSyms c).filterMap fun k => (instDecode? (c.symName k.name)).map Prod.fst) =
      ([] : List String) := by
  apply List.filterMap_eq_nil_iff.mpr
  intro k _
  cases hd : instDecode? (c.symName k.name) with
  | none => rfl
  | some p =>
    have hm : k.name ∈ Faithful.instIdx (Faithful.symCodesCD c) :=
      Faithful.mem_instIdx (Faithful.symCodesCD_eq c) (by rw [hd]; exact Option.some_ne_none p)
    rw [Faithful.instIdx_symCodesCD, noInstanceCandidates] at hm
    exact (List.not_mem_nil hm).elim

/-- Membership counts both numbered names and decoded heads of sorted instances. -/
theorem lacked_codes (n : String) :
    nodLackedB c n = (n != "inj" && n != "Lblite" && !gSymCodes.contains (KoreAML.Distinct.strCode n)) := by
  rw [nodLackedB_codes, decodedHeads]
  simp [gSymCodes]

set_option maxHeartbeats 4000000 in
/-- Each listed sentence applies a head whose name the model may assign. -/
theorem listed_absent : sents.all (fun ad => !(appHeadsOf ad.ax.pattern).all (gammaHasHead c)) = true := by
  apply listed_absent_of_lacked
  rw [show nodLackedB c = _ from funext lacked_codes]
  decide_all_blocks 10 26

/-! ## The arm on the tree -/

/-- The presentation's cell tree. -/
noncomputable def cells : List Cell := Cell.all defn.pres.topCell
/-- The tree's initializers, bottom up, written out. -/
def order : List String := ["LblinitGeneratedCounterCell", "LblinitKCell", "LblinitC63Cell", "LblinitC62Cell", "LblinitC61Cell", "LblinitC60Cell", "LblinitC59Cell", "LblinitC58Cell", "LblinitC57Cell", "LblinitC56Cell", "LblinitC55Cell", "LblinitC54Cell", "LblinitC53Cell", "LblinitC52Cell", "LblinitC51Cell", "LblinitC50Cell", "LblinitC49Cell", "LblinitC48Cell", "LblinitC47Cell", "LblinitC46Cell", "LblinitC45Cell", "LblinitC44Cell", "LblinitC43Cell", "LblinitC42Cell", "LblinitC41Cell", "LblinitC40Cell", "LblinitC39Cell", "LblinitC38Cell", "LblinitC37Cell", "LblinitC36Cell", "LblinitC35Cell", "LblinitC34Cell", "LblinitC33Cell", "LblinitC32Cell", "LblinitC31Cell", "LblinitC30Cell", "LblinitC29Cell", "LblinitC28Cell", "LblinitC27Cell", "LblinitC26Cell", "LblinitC25Cell", "LblinitC24Cell", "LblinitC23Cell", "LblinitC22Cell", "LblinitC21Cell", "LblinitC20Cell", "LblinitC19Cell", "LblinitC18Cell", "LblinitC17Cell", "LblinitC16Cell", "LblinitC15Cell", "LblinitC14Cell", "LblinitC13Cell", "LblinitC12Cell", "LblinitC11Cell", "LblinitC10Cell", "LblinitC9Cell", "LblinitC8Cell", "LblinitC7Cell", "LblinitC6Cell", "LblinitC5Cell", "LblinitC4Cell", "LblinitC3Cell", "LblinitC2Cell", "LblinitC1Cell", "LblinitGeneratedTopCell"]
/-- `order` is the presentation's tree's initializers, bottom up. -/
theorem order_eq : (cells.map (·.initLabel c)).reverse = order := by decide +kernel
/-- The symbols of the listed equations outside the tree: the getter and the projections. -/
def others : List String := ["LblgetGeneratedCounterCell", "Lblproject'Coln'Bool", "Lblproject'Coln'C10Cell", "Lblproject'Coln'C10CellFragment", "Lblproject'Coln'C10CellOpt", "Lblproject'Coln'C11Cell", "Lblproject'Coln'C11CellFragment", "Lblproject'Coln'C11CellOpt", "Lblproject'Coln'C12Cell", "Lblproject'Coln'C12CellFragment", "Lblproject'Coln'C12CellOpt", "Lblproject'Coln'C13Cell", "Lblproject'Coln'C13CellFragment", "Lblproject'Coln'C13CellOpt", "Lblproject'Coln'C14Cell", "Lblproject'Coln'C14CellFragment", "Lblproject'Coln'C14CellOpt", "Lblproject'Coln'C15Cell", "Lblproject'Coln'C15CellFragment", "Lblproject'Coln'C15CellOpt", "Lblproject'Coln'C16Cell", "Lblproject'Coln'C16CellFragment", "Lblproject'Coln'C16CellOpt", "Lblproject'Coln'C17Cell", "Lblproject'Coln'C17CellFragment", "Lblproject'Coln'C17CellOpt", "Lblproject'Coln'C18Cell", "Lblproject'Coln'C18CellFragment", "Lblproject'Coln'C18CellOpt", "Lblproject'Coln'C19Cell", "Lblproject'Coln'C19CellFragment", "Lblproject'Coln'C19CellOpt", "Lblproject'Coln'C1Cell", "Lblproject'Coln'C1CellFragment", "Lblproject'Coln'C1CellOpt", "Lblproject'Coln'C20Cell", "Lblproject'Coln'C20CellFragment", "Lblproject'Coln'C20CellOpt", "Lblproject'Coln'C21Cell", "Lblproject'Coln'C21CellFragment", "Lblproject'Coln'C21CellOpt", "Lblproject'Coln'C22Cell", "Lblproject'Coln'C22CellFragment", "Lblproject'Coln'C22CellOpt", "Lblproject'Coln'C23Cell", "Lblproject'Coln'C23CellFragment", "Lblproject'Coln'C23CellOpt", "Lblproject'Coln'C24Cell", "Lblproject'Coln'C24CellFragment", "Lblproject'Coln'C24CellOpt", "Lblproject'Coln'C25Cell", "Lblproject'Coln'C25CellFragment", "Lblproject'Coln'C25CellOpt", "Lblproject'Coln'C26Cell", "Lblproject'Coln'C26CellFragment", "Lblproject'Coln'C26CellOpt", "Lblproject'Coln'C27Cell", "Lblproject'Coln'C27CellFragment", "Lblproject'Coln'C27CellOpt", "Lblproject'Coln'C28Cell", "Lblproject'Coln'C28CellFragment", "Lblproject'Coln'C28CellOpt", "Lblproject'Coln'C29Cell", "Lblproject'Coln'C29CellFragment", "Lblproject'Coln'C29CellOpt", "Lblproject'Coln'C2Cell", "Lblproject'Coln'C2CellFragment", "Lblproject'Coln'C2CellOpt", "Lblproject'Coln'C30Cell", "Lblproject'Coln'C30CellFragment", "Lblproject'Coln'C30CellOpt", "Lblproject'Coln'C31Cell", "Lblproject'Coln'C31CellFragment", "Lblproject'Coln'C31CellOpt", "Lblproject'Coln'C32Cell", "Lblproject'Coln'C32CellFragment", "Lblproject'Coln'C32CellOpt", "Lblproject'Coln'C33Cell", "Lblproject'Coln'C33CellFragment", "Lblproject'Coln'C33CellOpt", "Lblproject'Coln'C34Cell", "Lblproject'Coln'C34CellFragment", "Lblproject'Coln'C34CellOpt", "Lblproject'Coln'C35Cell", "Lblproject'Coln'C35CellFragment", "Lblproject'Coln'C35CellOpt", "Lblproject'Coln'C36Cell", "Lblproject'Coln'C36CellFragment", "Lblproject'Coln'C36CellOpt", "Lblproject'Coln'C37Cell", "Lblproject'Coln'C37CellFragment", "Lblproject'Coln'C37CellOpt", "Lblproject'Coln'C38Cell", "Lblproject'Coln'C38CellFragment", "Lblproject'Coln'C38CellOpt", "Lblproject'Coln'C39Cell", "Lblproject'Coln'C39CellFragment", "Lblproject'Coln'C39CellOpt", "Lblproject'Coln'C3Cell", "Lblproject'Coln'C3CellFragment", "Lblproject'Coln'C3CellOpt", "Lblproject'Coln'C40Cell", "Lblproject'Coln'C40CellFragment", "Lblproject'Coln'C40CellOpt", "Lblproject'Coln'C41Cell", "Lblproject'Coln'C41CellFragment", "Lblproject'Coln'C41CellOpt", "Lblproject'Coln'C42Cell", "Lblproject'Coln'C42CellFragment", "Lblproject'Coln'C42CellOpt", "Lblproject'Coln'C43Cell", "Lblproject'Coln'C43CellFragment", "Lblproject'Coln'C43CellOpt", "Lblproject'Coln'C44Cell", "Lblproject'Coln'C44CellFragment", "Lblproject'Coln'C44CellOpt", "Lblproject'Coln'C45Cell", "Lblproject'Coln'C45CellFragment", "Lblproject'Coln'C45CellOpt", "Lblproject'Coln'C46Cell", "Lblproject'Coln'C46CellFragment", "Lblproject'Coln'C46CellOpt", "Lblproject'Coln'C47Cell", "Lblproject'Coln'C47CellFragment", "Lblproject'Coln'C47CellOpt", "Lblproject'Coln'C48Cell", "Lblproject'Coln'C48CellFragment", "Lblproject'Coln'C48CellOpt", "Lblproject'Coln'C49Cell", "Lblproject'Coln'C49CellFragment", "Lblproject'Coln'C49CellOpt", "Lblproject'Coln'C4Cell", "Lblproject'Coln'C4CellFragment", "Lblproject'Coln'C4CellOpt", "Lblproject'Coln'C50Cell", "Lblproject'Coln'C50CellFragment", "Lblproject'Coln'C50CellOpt", "Lblproject'Coln'C51Cell", "Lblproject'Coln'C51CellFragment", "Lblproject'Coln'C51CellOpt", "Lblproject'Coln'C52Cell", "Lblproject'Coln'C52CellFragment", "Lblproject'Coln'C52CellOpt", "Lblproject'Coln'C53Cell", "Lblproject'Coln'C53CellFragment", "Lblproject'Coln'C53CellOpt", "Lblproject'Coln'C54Cell", "Lblproject'Coln'C54CellFragment", "Lblproject'Coln'C54CellOpt", "Lblproject'Coln'C55Cell", "Lblproject'Coln'C55CellFragment", "Lblproject'Coln'C55CellOpt", "Lblproject'Coln'C56Cell", "Lblproject'Coln'C56CellFragment", "Lblproject'Coln'C56CellOpt", "Lblproject'Coln'C57Cell", "Lblproject'Coln'C57CellFragment", "Lblproject'Coln'C57CellOpt", "Lblproject'Coln'C58Cell", "Lblproject'Coln'C58CellFragment", "Lblproject'Coln'C58CellOpt", "Lblproject'Coln'C59Cell", "Lblproject'Coln'C59CellFragment", "Lblproject'Coln'C59CellOpt", "Lblproject'Coln'C5Cell", "Lblproject'Coln'C5CellFragment", "Lblproject'Coln'C5CellOpt", "Lblproject'Coln'C60Cell", "Lblproject'Coln'C60CellFragment", "Lblproject'Coln'C60CellOpt", "Lblproject'Coln'C61Cell", "Lblproject'Coln'C61CellFragment", "Lblproject'Coln'C61CellOpt", "Lblproject'Coln'C62Cell", "Lblproject'Coln'C62CellFragment", "Lblproject'Coln'C62CellOpt", "Lblproject'Coln'C63Cell", "Lblproject'Coln'C63CellFragment", "Lblproject'Coln'C63CellOpt", "Lblproject'Coln'C6Cell", "Lblproject'Coln'C6CellFragment", "Lblproject'Coln'C6CellOpt", "Lblproject'Coln'C7Cell", "Lblproject'Coln'C7CellFragment", "Lblproject'Coln'C7CellOpt", "Lblproject'Coln'C8Cell", "Lblproject'Coln'C8CellFragment", "Lblproject'Coln'C8CellOpt", "Lblproject'Coln'C9Cell", "Lblproject'Coln'C9CellFragment", "Lblproject'Coln'C9CellOpt", "Lblproject'Coln'GeneratedCounterCell", "Lblproject'Coln'GeneratedCounterCellOpt", "Lblproject'Coln'GeneratedTopCell", "Lblproject'Coln'GeneratedTopCellFragment", "Lblproject'Coln'Int", "Lblproject'Coln'K", "Lblproject'Coln'KCell", "Lblproject'Coln'KCellOpt", "Lblproject'Coln'KItem", "Lblproject'Coln'List", "Lblproject'Coln'Map", "Lblproject'Coln'Set"]
def names : List String := order ++ others

/-- **Each name is borne by no symbol of the semantics**, so no premise of the theory names it. -/
theorem names_ok : names.all (nodLackedB c) = true := by
  rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel


theorem rank : armRankB order eqsN = true := by decide +kernel
theorem hord : order.all names.contains = true := by decide +kernel
theorem fixed_ok : nodFixedB c = true := by decide +kernel

/-- The names' sorts at the tree's initializers, written out (`tbl_ok`). -/
def tblL : List (String × Option (Srt × Bool)) := [("LblinitGeneratedCounterCell", some (19, true)), ("LblinitKCell", some (219, false)), ("LblinitC63Cell", some (216, false)), ("LblinitC62Cell", some (213, false)), ("LblinitC61Cell", some (210, false)), ("LblinitC60Cell", some (207, false)), ("LblinitC59Cell", some (204, false)), ("LblinitC58Cell", some (201, false)), ("LblinitC57Cell", some (198, false)), ("LblinitC56Cell", some (195, false)), ("LblinitC55Cell", some (192, false)), ("LblinitC54Cell", some (189, false)), ("LblinitC53Cell", some (186, false)), ("LblinitC52Cell", some (183, false)), ("LblinitC51Cell", some (180, false)), ("LblinitC50Cell", some (177, false)), ("LblinitC49Cell", some (174, false)), ("LblinitC48Cell", some (171, false)), ("LblinitC47Cell", some (168, false)), ("LblinitC46Cell", some (165, false)), ("LblinitC45Cell", some (162, false)), ("LblinitC44Cell", some (159, false)), ("LblinitC43Cell", some (156, false)), ("LblinitC42Cell", some (153, false)), ("LblinitC41Cell", some (150, false)), ("LblinitC40Cell", some (147, false)), ("LblinitC39Cell", some (144, false)), ("LblinitC38Cell", some (141, false)), ("LblinitC37Cell", some (138, false)), ("LblinitC36Cell", some (135, false)), ("LblinitC35Cell", some (132, false)), ("LblinitC34Cell", some (129, false)), ("LblinitC33Cell", some (126, false)), ("LblinitC32Cell", some (123, false)), ("LblinitC31Cell", some (120, false)), ("LblinitC30Cell", some (117, false)), ("LblinitC29Cell", some (114, false)), ("LblinitC28Cell", some (111, false)), ("LblinitC27Cell", some (108, false)), ("LblinitC26Cell", some (105, false)), ("LblinitC25Cell", some (102, false)), ("LblinitC24Cell", some (99, false)), ("LblinitC23Cell", some (96, false)), ("LblinitC22Cell", some (93, false)), ("LblinitC21Cell", some (90, false)), ("LblinitC20Cell", some (87, false)), ("LblinitC19Cell", some (84, false)), ("LblinitC18Cell", some (81, false)), ("LblinitC17Cell", some (78, false)), ("LblinitC16Cell", some (75, false)), ("LblinitC15Cell", some (72, false)), ("LblinitC14Cell", some (69, false)), ("LblinitC13Cell", some (66, false)), ("LblinitC12Cell", some (63, false)), ("LblinitC11Cell", some (60, false)), ("LblinitC10Cell", some (57, false)), ("LblinitC9Cell", some (54, false)), ("LblinitC8Cell", some (51, false)), ("LblinitC7Cell", some (48, false)), ("LblinitC6Cell", some (45, false)), ("LblinitC5Cell", some (42, false)), ("LblinitC4Cell", some (39, false)), ("LblinitC3Cell", some (36, false)), ("LblinitC2Cell", some (33, false)), ("LblinitC1Cell", some (30, false)), ("LblinitGeneratedTopCell", some (17, false))]
def tf (n : String) : Option (Srt × Bool) := (tblL.find? (·.1 == n)).bind (·.2)

/-- **The table gives each initializer its right side's sort read through the table.** -/
theorem tbl_ok : nodTblB c names eqsN order tf = true := by
  unfold nodTblB; decide_all_blocks 22 2
/-- **The names' sorts are the table's.** -/
theorem nodR_eq : nodR c names eqsN order = nodRTbl c eqsN order tf := nodR_eq_tbl rank tbl_ok


/-- **The right sides are of the names' sorts** (`nodR`, read from the text). -/
theorem sorts_ok : nodOrderB c names eqsN order = true := by
  unfold nodOrderB; rw [nodR_eq]; decide_all_blocks 22 2


set_option maxHeartbeats 4000000 in
/-- **Each listed equation is one the lemmas hold of.** -/
theorem eqs_ok : eqIdx.all (nodSentEqB E.N E.src eqsN c cells names order sents) = true := by
  rw [show eqIdx = eqIdxInit ++ eqIdxProj from rfl]
  unfold nodSentEqB nodEqB
  rw [nodR_eq, List.all_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · decide_all_blocks 10 6
  · decide_all_blocks 13 15


/-- **Each listed `functional` axiom of a constant is a constant initializer's, of its right side's
sort.** -/
theorem funs_ok : funIdx.all (nodSentFunB c eqsN names order sents) = true := by decide +kernel

/-- `_-Map_` and `updateMap` are given their first argument. -/
def fs : List (String × Nat) :=
  [("Lbl'Unds'-Map'UndsUnds'MAP'Unds'Map'Unds'Map'Unds'Map", 2),
   ("LblupdateMap'LParUndsCommUndsRParUnds'MAP'Unds'Map'Unds'Map'Unds'Map", 2)]
/-- `_<=Map_` is given the value `false`. -/
def fv : List (String × Nat × GroundTerm) :=
  [("Lbl'Unds-LT-Eqls'Map'UndsUnds'MAP'Unds'Bool'Unds'Map'Unds'Map", 2, .dv Srt.bool (.bool false))]

/-- **The hooked map functions are none of the names, and each is borne by no symbol of the
semantics.** -/
theorem fs_ok : nodFunsLackedB c names fs fv = true := by
  unfold nodFunsLackedB; rw [show nodLackedB c = _ from funext lacked_codes]; decide +kernel
/-- **The `functional` axioms of `_-Map_` and `updateMap`: their first variable is of their sort.** -/
theorem funAt_ok : funAtIdx.all (nodSentFunAtB c fs sents) = true := by decide +kernel
/-- **The `functional` axiom of `_<=Map_`: `false` is of its sort.** -/
theorem funVal_ok : funValIdx.all (nodSentFunValB c fs fv sents) = true := by decide +kernel


/-- **For every H, one model of `Γc ∪ Γstep` of `c.withHooks H`, whose steps at configurations
are `Step`'s, in which each of the 273 no-direction sentences holds**: each listed equation at every
list of values of its variables' sorts, each listed `functional` axiom of a constant, and the
`functional` axioms of the hooked map functions at every list of values of their variables' sorts;
read as the account reads the text. Unlike the sibling instances it does not state `envOf m S = .ok E`:
the instance holds at any names the checks read (`nod_instance_funv_lacked_withHooks` is parametric in
them), no consumer reads that conjunct, and its decision alone exceeds 12 GiB on this text. -/
theorem nodir_instance (H : HookParams) :
    kore.modules.getLast? = some m ∧ eqsN.Sublist S.eqs ∧ listed = nodirClass ∧
    ∃ I : ML.Interpretation KoreAML.Sym Faithful.Model.Elem,
      (I ⊧ᴵP (Faithful.Γc (cH H) ∪ Faithful.Γstep (cH H))) ∧
      (∀ x y : Config (cH H), Step (cH H) x y ↔ ¬ (I ⊧ᴵ (den (cH H) x.val ⇒ ∼ KoreAML.sNext (den (cH H) y.val)))) ∧
      (∀ i ∈ eqIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ e, scanEqn (.axiom ad.ax) = some e ∧ NodEqn (cH H) I e) ∧
      (∀ i ∈ funIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ L S, nodFunctional? ad.ax = some (L, S) ∧ NodFun (cH H) I L S) ∧
      (∀ i ∈ funAtIdx ++ funValIdx, ∃ ad ∈ U.all, ad.index = i ∧ ∃ L xs S, nodFunctionalAt? ad.ax = some (L, xs, S) ∧
        NodFunAt (cH H) I L xs S) := by
  obtain ⟨I, h1, h2, h3, h4, h5, h6⟩ := nod_instance_funv_lacked_withHooks c coreOK fnHypH noRaw E.N E.src eqsN cells
    names order sents eqIdx funIdx fs fv funAtIdx funValIdx names_ok rank hord sorts_ok fixed_ok eqs_ok funs_ok fs_ok
    funAt_ok funVal_ok H
  have hU : ∀ ad ∈ sents, ad ∈ U.all := fun ad h => by
    rw [← sents_eq] at h; exact (List.mem_filter.mp h).1
  refine ⟨last_eq, eqsN_sub, listed_class, I, h1, h2, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨ad, ha, rest⟩ := h3 i hi; exact ⟨ad, hU ad ha, rest⟩
  · obtain ⟨ad, ha, rest⟩ := h4 i hi; exact ⟨ad, hU ad ha, rest⟩
  · rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨ad, ha, rest⟩ := h5 i hi; exact ⟨ad, hU ad ha, rest⟩
    · obtain ⟨ad, ha, rest⟩ := h6 i hi; exact ⟨ad, hU ad ha, rest⟩

/-- info: 'GenEqsNodirRdrConfigDeep.nodir_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodir_instance

end GenEqsNodirRdrConfigDeep
