module
public import FixedFour.Prune

/-! Independent audit for the minimally 4-tough unbounded-degree family
    answering Hasanvand's Problem 4.2 at toughness 4 in the negative.
    Every headline statement is unfolded down to primitive `Fin n -> Fin n -> Prop`,
    `Reach`, `AtLeast`, `List.Nodup`, `Deg`, and `minDeg`. -/
@[expose] public section
namespace AuditFixedFour
open FixedFour

/-- Negative answer to Hasanvand's Problem 4.2 at `t = 4`, unfolded down to primitives. -/
theorem audit_not_problem_4_2_unfolded :
    ∀ B : Nat, ∃ (n : Nat) (G : Fin n → Fin n → Prop),
      ((∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)) ∧
      (0 < n ∧ ∀ u v : Fin n, Reach G [] u v) ∧
      (∃ v w, v ≠ w ∧ ¬ G v w) ∧
      ((∃ v w, v ≠ w ∧ ¬ G v w) ∧
        (∀ X : List (Fin n), X.Nodup → ∀ k, 2 ≤ k → AtLeast G X k → 4 * k ≤ 1 * X.length) ∧
        (∃ X : List (Fin n), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeast G X k ∧ 4 * k = 1 * X.length) ∧
        ∀ x y, G x y → ¬ ∀ X : List (Fin n), X.Nodup → ∀ k, 2 ≤ k →
          AtLeast (fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) X k →
          4 * k ≤ 1 * X.length) ∧
      B < minDeg G :=
  not_hasanvand_problem_4_2_at_four

/-- Cut lower bound `|S| >= 4c + 3` on `H_m` for every odd `m >= 301` and `c >= 2`. -/
theorem audit_H_cut_lower_bound (m : Nat) (hm : 301 ≤ m) (hodd : m % 2 = 1)
    (S : List (Vtx m)) (hSn : S.Nodup) (c : Nat) (hc2 : 2 ≤ c)
    (ha : AtLeastG (Hadj m) S c) : 4 * c + 3 ≤ S.length :=
  H_cut_lower_bound hm hodd S hSn c hc2 ha

/-- Exact toughness 4 of `J_m = H_m - U` for every odd `m >= 301`. -/
theorem audit_J_exact_tough_4 (m : Nat) (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    ToughG (Jadj (m := m) (by omega)) 4 1 ∧ AttainedG (Jadj (m := m) (by omega)) 4 1 :=
  J_exact_tough_4 hm hodd

/-- Indispensability of every surviving cross edge in `J_m` for odd `m >= 5`. -/
theorem audit_cross_edge_indispensable (m : Nat) (hm : 5 ≤ m) (hodd : m % 2 = 1)
    (u v : JVtx m (by omega)) (hcross : u.val.1 ≠ v.val.1 ∧ u.val.2.2 = v.val.2.2) :
    ¬ ToughG (delEdgeG (Jadj (m := m) (by omega)) u v) 4 1 :=
  cross_edge_indispensable hm hodd hcross

/-- Minimal 4-toughness of the pruned graph `F_m` for every odd `m >= 301`. -/
theorem audit_Fm_minimally_tough_4 (m : Nat) (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    MinimallyToughG (Fm m (by omega)) 4 1 :=
  Fm_minimally_tough_4 hm hodd

/-- Concrete sanity check at `m = 301`: `10m - 3 = 3007`, `2m - 1 = 601`,
    `|S_0| = 8m - 1 = 2407 = 4 * 601 + 3`, `|S_0 \ U| = 2404 = 4 * 601`, `m - 3 = 298`. -/
theorem audit_m301_params :
    10 * 301 - 3 = 3007 ∧ 2 * 301 - 1 = 601 ∧ 8 * 301 - 1 = 2407 ∧
    4 * 601 + 3 = 2407 ∧ 8 * 301 - 4 = 2404 ∧ 4 * 601 = 2404 ∧ 301 - 3 = 298 := by
  decide

end AuditFixedFour

#print axioms FixedFour.not_hasanvand_problem_4_2_at_four
#print axioms FixedFour.FmFin_properties
#print axioms FixedFour.Fm_minimally_tough_4
#print axioms FixedFour.Fm_connected
#print axioms FixedFour.Fm_deg_ge
#print axioms FixedFour.J_exact_tough_4
#print axioms FixedFour.J_tough_4
#print axioms FixedFour.J_attained_4
#print axioms FixedFour.cross_edge_indispensable
#print axioms FixedFour.H_cut_lower_bound
#print axioms FixedFour.c_le_2m_sub_1
#print axioms FixedFour.S0_length
#print axioms FixedFour.S0_atLeast
#print axioms AuditFixedFour.audit_not_problem_4_2_unfolded
#print axioms AuditFixedFour.audit_H_cut_lower_bound
#print axioms AuditFixedFour.audit_J_exact_tough_4
#print axioms AuditFixedFour.audit_cross_edge_indispensable
#print axioms AuditFixedFour.audit_Fm_minimally_tough_4
#print axioms AuditFixedFour.audit_m301_params
