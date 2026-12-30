module
public import FixedFour.Defs

/-! Construction of `H_m` (on `10m` vertices), the sharp cut `S_0` with
    `c(H_m - S_0) = 2m - 1` and `|S_0| = 8m - 1 = 4c + 3`, the graph
    `J_m = H_m - U` (on `10m - 3` vertices), its cross-edge lower degree `m - 3`,
    and the indispensability of every surviving cross edge for 4-toughness. -/
@[expose] public section
namespace FixedFour

abbrev Z5 := Fin 5
abbrev Vtx (m : Nat) := Bool × Fin m × Z5

/-- Forward cyclic distance from `i` to `j` in `Z/m`. -/
def fwdDist (m : Nat) (i j : Fin m) : Nat := (j.val + m - i.val) % m

theorem fwdDist_self {m : Nat} (i : Fin m) : fwdDist m i i = 0 := by
  unfold fwdDist
  have : i.val + m - i.val = m := by omega
  rw [this, Nat.mod_self]

theorem fwdDist_eq_of_le {m : Nat} {i j : Fin m} (h : i.val ≤ j.val) :
    fwdDist m i j = j.val - i.val := by
  unfold fwdDist
  have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem fwdDist_eq_of_gt {m : Nat} {i j : Fin m} (h : j.val < i.val) :
    fwdDist m i j = j.val + m - i.val := by
  unfold fwdDist
  exact Nat.mod_eq_of_lt (by omega)

theorem fwdDist_pos_lt {m : Nat} {i j : Fin m} (hne : i ≠ j) :
    1 ≤ fwdDist m i j ∧ fwdDist m i j < m := by
  by_cases h : i.val ≤ j.val
  · rw [fwdDist_eq_of_le h]
    have hlt : i.val < j.val := Classical.byContradiction (fun hge => hne (Fin.ext (by omega)))
    omega
  · rw [fwdDist_eq_of_gt (by omega)]; omega

theorem fwdDist_add_symm {m : Nat} {i j : Fin m} (hne : i ≠ j) :
    fwdDist m i j + fwdDist m j i = m := by
  by_cases h : i.val ≤ j.val
  · have hlt : i.val < j.val := Classical.byContradiction (fun hge => hne (Fin.ext (by omega)))
    rw [fwdDist_eq_of_le h, fwdDist_eq_of_gt hlt]; omega
  · rw [fwdDist_eq_of_gt (by omega), fwdDist_eq_of_le (by omega)]; omega

theorem fwdDist_odd_flip {m : Nat} (hodd : m % 2 = 1) {i j : Fin m} (hne : i ≠ j) :
    fwdDist m i j % 2 = 1 ↔ fwdDist m j i % 2 = 0 := by
  have := fwdDist_add_symm hne; omega

theorem fwdDist_one_iff {m : Nat} (hm : 2 ≤ m) {i j : Fin m} :
    fwdDist m i j = 1 ↔ j.val = (i.val + 1) % m := by
  by_cases h : i.val ≤ j.val
  · rw [fwdDist_eq_of_le h]
    by_cases hl : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hl]; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self]; omega
  · rw [fwdDist_eq_of_gt (by omega)]
    by_cases hl : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hl]; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self]; omega

/-- Directed colour shift for rule 3: `+2` on side `A` (`false`), `-2` on side `B` (`true`). -/
def shift3 (s : Bool) (x : Z5) : Z5 := if s = false then x + 2 else x - 2

theorem shift3_neg (s : Bool) (x : Z5) : shift3 (!s) (-x) = -(shift3 s x) := by
  cases s <;> revert x <;> decide

/-- Adjacency of `H_m` on `Bool × Fin m × Fin 5`. -/
def Hadj (m : Nat) (u v : Vtx m) : Prop :=
  (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2) ∨
  (u.1 ≠ v.1 ∧ u.2.2 = v.2.2) ∨
  (u.1 = v.1 ∧ (fwdDist m u.2.1 v.2.1 = 1 ∨ fwdDist m v.2.1 u.2.1 = 1) ∧ u.2.2 = v.2.2) ∨
  (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧
    ((fwdDist m u.2.1 v.2.1 % 2 = 1 ∧ v.2.2 = shift3 u.1 u.2.2) ∨
     (fwdDist m v.2.1 u.2.1 % 2 = 1 ∧ u.2.2 = shift3 u.1 v.2.2)))

def HadjBool (m : Nat) (u v : Vtx m) : Bool :=
  (u.1 == v.1 && u.2.1 == v.2.1 && u.2.2 != v.2.2) ||
  (u.1 != v.1 && u.2.2 == v.2.2) ||
  (u.1 == v.1 && (fwdDist m u.2.1 v.2.1 == 1 || fwdDist m v.2.1 u.2.1 == 1) && u.2.2 == v.2.2) ||
  (u.1 == v.1 && u.2.1 != v.2.1 &&
    ((fwdDist m u.2.1 v.2.1 % 2 == 1 && v.2.2 == shift3 u.1 u.2.2) ||
     (fwdDist m v.2.1 u.2.1 % 2 == 1 && u.2.2 == shift3 u.1 v.2.2)))

theorem HadjBool_iff (m : Nat) (u v : Vtx m) : HadjBool m u v = true ↔ Hadj m u v := by
  simp only [HadjBool, Hadj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    and_assoc, or_assoc]

theorem simple_H (m : Nat) : SimpleG (Hadj m) := by
  constructor
  · intro u h
    rcases h with ⟨_, _, hne⟩ | ⟨hne, _⟩ | ⟨_, h1 | h1, _⟩ | ⟨_, hne, _⟩
    · exact hne rfl
    · exact hne rfl
    · rw [fwdDist_self] at h1; omega
    · rw [fwdDist_self] at h1; omega
    · exact hne rfl
  · intro u v h
    rcases h with ⟨hs, hp, hc⟩ | ⟨hs, hc⟩ | ⟨hs, hd, hc⟩ | ⟨hs, hp, h3⟩
    · exact Or.inl ⟨hs.symm, hp.symm, hc.symm⟩
    · exact Or.inr (Or.inl ⟨hs.symm, hc.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hs.symm, hd.symm, hc.symm⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨hs.symm, hp.symm, ?_⟩))
      rw [← hs]; exact h3.symm

/-- Side-swap + colour-negation involution automorphism of `H_m`. -/
def flipV {m : Nat} (v : Vtx m) : Vtx m := (!v.1, v.2.1, -v.2.2)

theorem flipV_invol {m : Nat} (v : Vtx m) : flipV (flipV v) = v := by
  rcases v with ⟨s, i, x⟩
  simp only [flipV, Bool.not_not]
  have hx : -(-x) = x := by revert x; decide
  rw [hx]

theorem flipV_adj {m : Nat} (u v : Vtx m) : Hadj m (flipV u) (flipV v) ↔ Hadj m u v := by
  have hneg_eq : ∀ x y : Z5, -x = -y ↔ x = y := by decide
  have hneg_ne : ∀ x y : Z5, -x ≠ -y ↔ x ≠ y := by decide
  have hsT : ∀ x : Z5, shift3 true (-x) = -shift3 false x := by decide
  have hsF : ∀ x : Z5, shift3 false (-x) = -shift3 true x := by decide
  rcases u with ⟨su, iu, xu⟩; rcases v with ⟨sv, iv, xv⟩
  cases su <;> cases sv <;>
    simp only [Hadj, flipV, Bool.not_false, Bool.not_true, hneg_eq, hneg_ne, hsT, hsF,
      ne_eq, not_true_eq_false, not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true]
  all_goals simp

theorem rule3_A_iff {m : Nat} (hodd : m % 2 = 1) {i j : Fin m} {x y : Z5}
    (hne : i ≠ j) (hf : fwdDist m i j % 2 = 1) :
    Hadj m (false, i, x) (false, j, y) ↔
      ((fwdDist m i j = 1 ∨ fwdDist m j i = 1) ∧ x = y) ∨ y = x + 2 := by
  have hf2 : fwdDist m j i % 2 = 0 := (fwdDist_odd_flip hodd hne).mp hf
  simp only [Hadj, shift3, ↓reduceIte, hne, true_and, ne_eq, not_true_eq_false, false_and,
    false_or, not_false_eq_true, hf, hf2, (by decide : (0 : Nat) ≠ 1)]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Enumeration of all `10m` vertices of `H_m`. -/
def allVtx (m : Nat) : List (Vtx m) :=
  [false, true].flatMap (fun s =>
    (List.finRange m).flatMap (fun i =>
      (List.finRange 5).map (fun x => (s, i, x))))

theorem mem_allVtx {m : Nat} (v : Vtx m) : v ∈ allVtx m := by
  rcases v with ⟨s, i, x⟩
  refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  exact List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩

theorem allVtx_nodup (m : Nat) : (allVtx m).Nodup := by
  unfold allVtx
  have hinner : ∀ (s : Bool) (i : Fin m), ((List.finRange 5).map (fun x => (s, i, x))).Nodup :=
    fun s i => nodup_map_inj (List.nodup_finRange 5) (fun x y h => by
      simpa using congrArg (fun t : Vtx m => t.2.2) h)
  have hmid : ∀ s : Bool, ((List.finRange m).flatMap (fun i =>
      (List.finRange 5).map (fun x => (s, i, x)))).Nodup := by
    intro s
    have haux : ∀ is : List (Fin m), is.Nodup →
        (is.flatMap (fun i => (List.finRange 5).map (fun x => (s, i, x)))).Nodup := by
      intro is; induction is with
      | nil => intro _; exact .nil
      | cons a rest ih =>
        intro hn; rw [List.nodup_cons] at hn
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hinner s a, ih hn.2, ?_⟩
        intro u hu v hv heq; subst heq
        rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        rcases List.mem_flatMap.mp hv with ⟨b, hb, hv'⟩
        rcases List.mem_map.mp hv' with ⟨y, _, hy⟩
        have hab : b = a := congrArg (fun t : Vtx m => t.2.1) hy
        exact hn.1 (hab ▸ hb)
    exact haux (List.finRange m) (List.nodup_finRange m)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.nodup_append]
  refine ⟨hmid false, hmid true, ?_⟩
  intro u hu v hv heq; subst heq
  rcases List.mem_flatMap.mp hu with ⟨i, _, hi⟩
  rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
  rcases List.mem_flatMap.mp hv with ⟨j, _, hj⟩
  rcases List.mem_map.mp hj with ⟨y, _, hy⟩
  have : true = false := congrArg Prod.fst hy
  cases this

theorem allVtx_length (m : Nat) : (allVtx m).length = 10 * m := by
  have hsum : ∀ (xs : List (Fin m)) (s : Bool),
      (xs.flatMap (fun i => (List.finRange 5).map (fun x => (s, i, x)))).length = 5 * xs.length := by
    intro xs s; induction xs with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]; omega
  simp only [allVtx, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  rw [hsum, hsum, List.length_finRange]; omega

/-! ## The sharp cut `S_0` and the deletion set `U` -/

def kept0 (m : Nat) (v : Vtx m) : Bool :=
  if v.1 = false then
    if v.2.1.val = 0 then (v.2.2 == 0) || (v.2.2 == 2)
    else if v.2.1.val = 1 then v.2.2 == 1
    else if v.2.1.val = 2 then v.2.2 == 2
    else if v.2.1.val % 2 = 1 then v.2.2 == 0
    else v.2.2 == 1
  else
    if v.2.1.val % 2 = 0 then v.2.2 == 3 else v.2.2 == 4

def S0 (m : Nat) : List (Vtx m) := (allVtx m).filter (fun v => !kept0 m v)

theorem S0_nodup (m : Nat) : (S0 m).Nodup := (allVtx_nodup m).filter _

theorem mem_S0_iff {m : Nat} (v : Vtx m) : v ∈ S0 m ↔ kept0 m v = false := by
  simp [S0, mem_allVtx]

theorem all_A3_in_S0 (m : Nat) (i : Fin m) : (false, i, 3) ∈ S0 m := by
  rw [mem_S0_iff]; unfold kept0
  dsimp only
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val = 1
    · simp [h1]
    · by_cases h2 : i.val = 2
      · simp [h2]
      · by_cases hp : i.val % 2 = 1 <;> simp [h0, h1, h2, hp] <;> decide

private theorem count_kept_A {m : Nat} (hm : 3 ≤ m) (_hodd : m % 2 = 1) :
    ((List.finRange m).flatMap (fun i =>
      ((List.finRange 5).map (fun x => (false, i, x))).filter (kept0 m))).length = m + 1 := by
  have hlen02 : ((List.finRange 5).filter (fun x => (x == (0 : Z5)) || (x == (2 : Z5)))).length = 2 := by decide
  have hlen1 : ∀ c : Z5, ((List.finRange 5).filter (fun x => x == c)).length = 1 := by decide
  have hpos : ∀ i : Fin m,
      (((List.finRange 5).map (fun x => (false, i, x))).filter (kept0 m)).length =
        if i.val = 0 then 2 else 1 := by
    intro i; rw [List.filter_map, List.length_map]
    by_cases h0 : i.val = 0
    · simp only [Function.comp_def, kept0, h0, ↓reduceIte]; exact hlen02
    · by_cases h1 : i.val = 1
      · simp only [Function.comp_def, kept0, h1, ↓reduceIte]; exact hlen1 1
      · by_cases h2 : i.val = 2
        · simp only [Function.comp_def, kept0, h2, ↓reduceIte]; exact hlen1 2
        · by_cases hp : i.val % 2 = 1
          · simp only [Function.comp_def, kept0, h0, h1, h2, hp, ↓reduceIte]; exact hlen1 0
          · simp only [Function.comp_def, kept0, h0, h1, h2, hp, ↓reduceIte]; exact hlen1 1
  have hsum : ∀ xs : List (Fin m),
      (xs.flatMap (fun i =>
        ((List.finRange 5).map (fun x => (false, i, x))).filter (kept0 m))).length =
      (xs.map (fun i => if i.val = 0 then 2 else 1)).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.length_append, hpos a, ih]
  rw [hsum]
  have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ List.finRange m := List.mem_finRange _
  have haux : ∀ xs : List (Fin m), xs.Nodup →
      (xs.map (fun i => if i.val = 0 then 2 else 1)).sum =
        xs.length + (if (⟨0, by omega⟩ : Fin m) ∈ xs then 1 else 0) := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hn; rw [List.nodup_cons] at hn
      have hih := ih hn.2
      by_cases ha : a.val = 0
      · have heq : a = ⟨0, by omega⟩ := Fin.ext ha
        have hcond : (⟨0, by omega⟩ : Fin m) = a := heq.symm
        simp [ha, hcond, hn.1] at hih ⊢; omega
      · have hne : (⟨0, by omega⟩ : Fin m) ≠ a := fun e => ha (congrArg Fin.val e.symm)
        by_cases hmr : (⟨0, by omega⟩ : Fin m) ∈ rest <;> simp [ha, hne, hmr] at hih ⊢ <;> omega
  have h1 := haux (List.finRange m) (List.nodup_finRange m)
  rw [ite_eq_left h0_mem, List.length_finRange] at h1
  exact h1

private theorem count_kept_B (m : Nat) :
    ((List.finRange m).flatMap (fun i =>
      ((List.finRange 5).map (fun x => (true, i, x))).filter (kept0 m))).length = m := by
  have hlen1 : ∀ c : Z5, ((List.finRange 5).filter (fun x => x == c)).length = 1 := by decide
  have hpos : ∀ i : Fin m,
      (((List.finRange 5).map (fun x => (true, i, x))).filter (kept0 m)).length = 1 := by
    intro i; rw [List.filter_map, List.length_map]
    by_cases hp : i.val % 2 = 0
    · simp only [Function.comp_def, kept0, Bool.true_eq_false, hp, ↓reduceIte]; exact hlen1 3
    · simp only [Function.comp_def, kept0, Bool.true_eq_false, hp, ↓reduceIte]; exact hlen1 4
  have hsum : ∀ xs : List (Fin m),
      (xs.flatMap (fun i =>
        ((List.finRange 5).map (fun x => (true, i, x))).filter (kept0 m))).length = xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.length_append, hpos a, ih]; omega
  rw [hsum, List.length_finRange]

theorem kept0_list_length {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ((allVtx m).filter (kept0 m)).length = 2 * m + 1 := by
  have hflat : ∀ (s : Bool),
      ((List.finRange m).flatMap (fun i => (List.finRange 5).map (fun x => (s, i, x)))).filter (kept0 m) =
      (List.finRange m).flatMap (fun i => ((List.finRange 5).map (fun x => (s, i, x))).filter (kept0 m)) := by
    intro s; rw [List.filter_flatMap]
  simp only [allVtx, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
    List.length_append, hflat]
  rw [count_kept_A hm hodd, count_kept_B m]; omega

theorem S0_length {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    (S0 m).length = 8 * m - 1 := by
  have hpart := filter_len_add (xs := allVtx m) (kept0 m)
  rw [kept0_list_length hm hodd, allVtx_length m] at hpart
  change ((allVtx m).filter (fun v => !kept0 m v)).length = 8 * m - 1
  omega

private theorem kept0_A_color {m : Nat} {i : Fin m} {x : Z5} (h : kept0 m (false, i, x) = true) :
    (i.val = 0 ∧ (x = 0 ∨ x = 2)) ∨
    (i.val = 1 ∧ x = 1) ∨
    (i.val = 2 ∧ x = 2) ∨
    (3 ≤ i.val ∧ i.val % 2 = 1 ∧ x = 0) ∨
    (3 ≤ i.val ∧ i.val % 2 = 0 ∧ x = 1) := by
  unfold kept0 at h
  by_cases h0 : i.val = 0
  · simp [h0] at h; exact Or.inl ⟨h0, h⟩
  · by_cases h1 : i.val = 1
    · simp [h1] at h; exact Or.inr (Or.inl ⟨h1, h⟩)
    · by_cases h2 : i.val = 2
      · simp [h2] at h; exact Or.inr (Or.inr (Or.inl ⟨h2, h⟩))
      · by_cases hp : i.val % 2 = 1
        · simp [h0, h1, h2, hp] at h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hp, h⟩)))
        · simp [h0, h1, h2, hp] at h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h⟩)))

private theorem kept0_B_color {m : Nat} {i : Fin m} {x : Z5} (h : kept0 m (true, i, x) = true) :
    (i.val % 2 = 0 ∧ x = 3) ∨ (i.val % 2 = 1 ∧ x = 4) := by
  unfold kept0 at h
  by_cases hp : i.val % 2 = 0
  · simp [hp] at h; exact Or.inl ⟨hp, h⟩
  · simp [hp] at h; exact Or.inr ⟨by omega, h⟩

theorem kept0_edges_exact {m : Nat} (hm : 5 ≤ m) (hodd : m % 2 = 1)
    {u v : Vtx m} (hu : kept0 m u = true) (hv : kept0 m v = true) (he : Hadj m u v) :
    (u = (false, ⟨0, by omega⟩, 0) ∧ v = (false, ⟨0, by omega⟩, 2)) ∨
    (u = (false, ⟨0, by omega⟩, 2) ∧ v = (false, ⟨0, by omega⟩, 0)) ∨
    (u = (true, ⟨m - 1, by omega⟩, 3) ∧ v = (true, ⟨0, by omega⟩, 3)) ∨
    (u = (true, ⟨0, by omega⟩, 3) ∧ v = (true, ⟨m - 1, by omega⟩, 3)) := by
  rcases u with ⟨su, i, x⟩; rcases v with ⟨sv, j, y⟩
  have hdisj_AB : ∀ x' y' : Z5, (x' = 0 ∨ x' = 1 ∨ x' = 2) → (y' = 3 ∨ y' = 4) → x' ≠ y' := by decide
  have h02_no_other : ∀ {a b : Fin m}, a ≠ b →
      (a.val = 0 ∨ (3 ≤ a.val ∧ a.val % 2 = 1)) →
      (b.val = 0 ∨ b.val = 2) → fwdDist m a b % 2 = 0 := by
    intro a b hab ha hb
    rcases ha with ha0 | ⟨ha3, hap⟩
    · rcases hb with hb0 | hb2
      · exact False.elim (hab (Fin.ext (by omega)))
      · rw [fwdDist_eq_of_le (by omega)]; omega
    · rcases hb with hb0 | hb2
      · rw [fwdDist_eq_of_gt (by omega)]; omega
      · rw [fwdDist_eq_of_gt (by omega)]; omega
  rcases he with ⟨hs, hp, hne⟩ | ⟨hs, hce⟩ | ⟨hs, hcon, hce⟩ | ⟨hs, hp, h3⟩
  · -- rule 0: clique at same position
    simp only at hs hp hne; subst hs; subst hp
    cases su
    · rcases kept0_A_color hu with ⟨hi0, hx⟩ | ⟨hi1, rfl⟩ | ⟨hi2, rfl⟩ | ⟨hi3, _, rfl⟩ | ⟨hi3, _, rfl⟩ <;>
      rcases kept0_A_color hv with ⟨hj0, hy⟩ | ⟨hj1, rfl⟩ | ⟨hj2, rfl⟩ | ⟨hj3, _, rfl⟩ | ⟨hj3, _, rfl⟩
      all_goals try omega
      all_goals try exact False.elim (hne rfl)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hne rfl)
      · exact Or.inl ⟨by congr 1; congr 1; exact Fin.ext hi0, by congr 1; congr 1; exact Fin.ext hi0⟩
      · exact Or.inr (Or.inl ⟨by congr 1; congr 1; exact Fin.ext hi0, by congr 1; congr 1; exact Fin.ext hi0⟩)
      · exact False.elim (hne rfl)
    · rcases kept0_B_color hu with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ <;>
      rcases kept0_B_color hv with ⟨hp2, rfl⟩ | ⟨hp2, rfl⟩ <;>
        first | omega | exact False.elim (hne rfl)
  · -- rule 1: cross edge impossible
    simp only at hs hce
    cases su <;> cases sv
    · exact False.elim (hs rfl)
    · have hA : x = 0 ∨ x = 1 ∨ x = 2 := by
        rcases kept0_A_color hu with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      have hB : y = 3 ∨ y = 4 := by rcases kept0_B_color hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      exact False.elim (hdisj_AB x y hA hB hce)
    · have hB : x = 3 ∨ x = 4 := by rcases kept0_B_color hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hA : y = 0 ∨ y = 1 ∨ y = 2 := by
        rcases kept0_A_color hv with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      exact False.elim (hdisj_AB y x hA hB hce.symm)
    · exact False.elim (hs rfl)
  · -- rule 2: consecutive positions with equal colour
    simp only at hs hcon hce; subst hs
    have hstep : j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by
      rcases hcon with h1 | h1
      · exact Or.inl ((fwdDist_one_iff (by omega)).mp h1)
      · exact Or.inr ((fwdDist_one_iff (by omega)).mp h1)
    have hstep_ne : ∀ (a b : Fin m), (b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m) →
        (a.val = 0 → b.val = 1 ∨ b.val = m - 1) ∧
        (a.val = 1 → b.val = 0 ∨ b.val = 2) ∧
        (a.val = 2 → b.val = 1 ∨ b.val = 3) ∧
        (3 ≤ a.val → a.val % 2 = 1 → b.val % 2 = 0) ∧
        (3 ≤ a.val → a.val % 2 = 0 → (b.val = 0 ∨ b.val % 2 = 1)) := by
      have hsucc : ∀ p q : Fin m, q.val = (p.val + 1) % m →
          (p.val + 1 < m ∧ q.val = p.val + 1) ∨ (p.val = m - 1 ∧ q.val = 0) := by
        intro p q hq
        by_cases hlt : p.val + 1 < m
        · left; exact ⟨hlt, by rwa [Nat.mod_eq_of_lt hlt] at hq⟩
        · right; have hp' : p.val = m - 1 := by omega
          rw [show p.val + 1 = m by omega, Nat.mod_self] at hq; exact ⟨hp', hq⟩
      intro a b hs'
      have hcases : (a.val + 1 < m ∧ b.val = a.val + 1) ∨ (a.val = m - 1 ∧ b.val = 0) ∨
          (b.val + 1 < m ∧ a.val = b.val + 1) ∨ (b.val = m - 1 ∧ a.val = 0) := by
        rcases hs' with h | h
        · rcases hsucc a b h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · rcases hsucc b a h with h1 | h2
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h2))
      rcases hcases with ⟨_, h⟩ | ⟨ha', hb'⟩ | ⟨_, h⟩ | ⟨hb', ha'⟩ <;>
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega,
               fun _ _ => by omega, fun _ _ => by omega⟩
    have hpar_step : ∀ (a b : Fin m), (b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m) →
        a.val % 2 = b.val % 2 → (a.val = m - 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = m - 1) := by
      intro a b hs' hpe
      rcases hs' with h | h
      · by_cases hl : a.val + 1 < m
        · rw [Nat.mod_eq_of_lt hl] at h; omega
        · have ham : a.val = m - 1 := by omega
          rw [show a.val + 1 = m by omega, Nat.mod_self] at h; exact Or.inl ⟨ham, h⟩
      · by_cases hl : b.val + 1 < m
        · rw [Nat.mod_eq_of_lt hl] at h; omega
        · have hbm : b.val = m - 1 := by omega
          rw [show b.val + 1 = m by omega, Nat.mod_self] at h; exact Or.inr ⟨h, hbm⟩
    cases su
    · have hst := hstep_ne i j hstep
      have hst_rev := hstep_ne j i hstep.symm
      have hcol_ne : ∀ (p q : Fin m) (cp cq : Z5),
          kept0 m (false, p, cp) = true → kept0 m (false, q, cq) = true →
          (q.val = (p.val + 1) % m ∨ p.val = (q.val + 1) % m) → cp ≠ cq := by
        intro p q cp cq hp' hq' hs' heq
        have hs1 := hstep_ne p q hs'
        have hs2 := hstep_ne q p hs'.symm
        have hp_col := kept0_A_color hp'; have hq_col := kept0_A_color hq'
        subst heq
        rcases hp_col with ⟨hp0, hcx⟩ | ⟨hp1, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hp3, hpp, rfl⟩ | ⟨hp3, hpp, rfl⟩
        · have hq01 := hs1.1 hp0
          rcases hq_col with ⟨hq0, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hqp, _⟩ | ⟨_, _, hc⟩
          · omega
          · rcases hcx with rfl | rfl <;> exact absurd hc (by decide)
          · rcases hcx with rfl | rfl
            · exact absurd hc (by decide)
            · omega
          · omega
          · rcases hcx with rfl | rfl <;> exact absurd hc (by decide)
        · have hq02 := hs1.2.1 hp1
          rcases hq_col with ⟨_, hc⟩ | ⟨hq1, _⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨hq3, _, _⟩
          · rcases hc with hc | hc <;> exact absurd hc (by decide)
          · omega
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · omega
        · have hq13 := hs1.2.2.1 hp2
          rcases hq_col with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hq2, _⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
          · rcases hc with hc | hc
            · exact absurd hc (by decide)
            · omega
          · exact absurd hc (by decide)
          · omega
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
        · have hqev := hs1.2.2.2.1 hp3 hpp
          rcases hq_col with ⟨hq0, hc⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, hqp, _⟩ | ⟨_, _, hc⟩
          · rcases hc with hc | hc
            · have := hs2.1 hq0; omega
            · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · omega
          · exact absurd hc (by decide)
        · have hqod := hs1.2.2.2.2 hp3 hpp
          rcases hq_col with ⟨_, hc⟩ | ⟨hq1, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hqp, _⟩
          · rcases hc with hc | hc <;> exact absurd hc (by decide)
          · have := hs2.2.1 hq1; omega
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · omega
      exact False.elim (hcol_ne i j x y hu hv hstep hce)
    · rcases kept0_B_color hu with ⟨hpi, rfl⟩ | ⟨hpi, rfl⟩ <;>
      rcases kept0_B_color hv with ⟨hpj, rfl⟩ | ⟨hpj, rfl⟩
      · rcases hpar_step i j hstep (by omega) with ⟨him, hj0⟩ | ⟨hi0, hjm⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by congr 1; congr 1; exact Fin.ext him, by congr 1; congr 1; exact Fin.ext hj0⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by congr 1; congr 1; exact Fin.ext hi0, by congr 1; congr 1; exact Fin.ext hjm⟩))
      · cases hce
      · cases hce
      · rcases hpar_step i j hstep (by omega) with ⟨him, _⟩ | ⟨hi0, _⟩ <;> omega
  · -- rule 3: impossible on both sides
    simp only at hs hp h3; subst hs
    cases su
    · have hA_x : x = 0 ∨ x = 1 ∨ x = 2 := by
        rcases kept0_A_color hu with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      have hA_y : y = 0 ∨ y = 1 ∨ y = 2 := by
        rcases kept0_A_color hv with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
      have hpair : ∀ a b : Z5, (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) → b = a + 2 → a = 0 ∧ b = 2 := by decide
      rcases h3 with ⟨hf, hc⟩ | ⟨hf, hc⟩
      · obtain ⟨rfl, rfl⟩ := hpair x y hA_x hA_y hc
        have ha : i.val = 0 ∨ (3 ≤ i.val ∧ i.val % 2 = 1) := by
          rcases kept0_A_color hu with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h3, hp', _⟩ | ⟨_, _, h⟩ <;>
            first | exact Or.inl h | exact Or.inr ⟨h3, hp'⟩ | exact False.elim (by cases h)
        have hb : j.val = 0 ∨ j.val = 2 := by
          rcases kept0_A_color hv with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
            first | exact Or.inl h | exact Or.inr h | exact False.elim (by cases h)
        have := h02_no_other hp ha hb; omega
      · obtain ⟨rfl, rfl⟩ := hpair y x hA_y hA_x hc
        have ha : j.val = 0 ∨ (3 ≤ j.val ∧ j.val % 2 = 1) := by
          rcases kept0_A_color hv with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h3, hp', _⟩ | ⟨_, _, h⟩ <;>
            first | exact Or.inl h | exact Or.inr ⟨h3, hp'⟩ | exact False.elim (by cases h)
        have hb : i.val = 0 ∨ i.val = 2 := by
          rcases kept0_A_color hu with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
            first | exact Or.inl h | exact Or.inr h | exact False.elim (by cases h)
        have := h02_no_other hp.symm ha hb; omega
    · have hB_x : x = 3 ∨ x = 4 := by rcases kept0_B_color hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hB_y : y = 3 ∨ y = 4 := by rcases kept0_B_color hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hno : ∀ a b : Z5, (a = 3 ∨ a = 4) → (b = 3 ∨ b = 4) → b ≠ a - 2 := by decide
      rcases h3 with ⟨_, hc⟩ | ⟨_, hc⟩
      · exact False.elim (hno x y hB_x hB_y hc)
      · exact False.elim (hno y x hB_y hB_x hc)

theorem S0_atLeast {m : Nat} (hm : 5 ≤ m) (hodd : m % 2 = 1) :
    AtLeastG (Hadj m) (S0 m) (2 * m - 1) := by
  let drop1 : Vtx m := (false, ⟨0, by omega⟩, 2)
  let drop2 : Vtx m := (true, ⟨0, by omega⟩, 3)
  let reps := (allVtx m).filter (fun v => kept0 m v && (v != drop1) && (v != drop2))
  have hrep_sub : ∀ v ∈ reps, kept0 m v = true ∧ v ≠ drop1 ∧ v ≠ drop2 := by
    intro v hv
    have hp := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hrep_len : reps.length = 2 * m - 1 := by
    let K := (allVtx m).filter (kept0 m)
    have hKn : K.Nodup := (allVtx_nodup m).filter _
    have hd1 : drop1 ∈ K := List.mem_filter.mpr ⟨mem_allVtx _, by simp [kept0, drop1]⟩
    have hd2 : drop2 ∈ K := List.mem_filter.mpr ⟨mem_allVtx _, by simp [kept0, drop2]⟩
    have hne : drop1 ≠ drop2 := fun e => by cases congrArg Prod.fst e
    have heq_len : reps.length + 2 = K.length := by
      have hnd2 : ([drop1, drop2] : List (Vtx m)).Nodup := by simp [hne]
      have hsub : ∀ v ∈ ([drop1, drop2] : List (Vtx m)), v ∈ K := by
        intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
      have h1 := nodup_filter_compl_len hKn hnd2 hsub
      have h2 : K.filter (fun v => decide (v ∉ [drop1, drop2])) = reps := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro v _
        by_cases h1' : v = drop1 <;> by_cases h2' : v = drop2 <;> by_cases hk : kept0 m v = true <;>
          simp [h1', h2', hk]
      rw [h2] at h1; exact h1
    rw [kept0_list_length (by omega) hodd] at heq_len; omega
  have hrep_nd : reps.Nodup := (allVtx_nodup m).filter _
  refine ⟨fun i => reps.get (i.cast hrep_len.symm),
    fun i => by rw [mem_S0_iff, (hrep_sub _ (List.get_mem _ _)).1]; decide, ?_⟩
  intro i j hij hr
  have hreach_eq : ∀ a b, ReachG (Hadj m) (S0 m) a b →
      a = b ∨
      (a = (false, ⟨0, by omega⟩, 0) ∧ b = drop1) ∨
      (a = drop1 ∧ b = (false, ⟨0, by omega⟩, 0)) ∨
      (a = (true, ⟨m - 1, by omega⟩, 3) ∧ b = drop2) ∨
      (a = drop2 ∧ b = (true, ⟨m - 1, by omega⟩, 3)) := by
    intro a b hrr; induction hrr with
    | refl _ => exact Or.inl rfl
    | @step w y h1 he hw ih =>
      have hkw : kept0 m w = true := by
        have := (mt (mem_S0_iff w).mpr) h1.live.2; cases h : kept0 m w <;> simp_all
      have hky : kept0 m y = true := by
        have := (mt (mem_S0_iff y).mpr) hw; cases h : kept0 m y <;> simp_all
      have hst := kept0_edges_exact hm hodd hkw hky he
      have hne_0d1 : (false, (⟨0, by omega⟩ : Fin m), (0 : Z5)) ≠ drop1 := fun e => by
        have := congrArg (fun t : Vtx m => t.2.2) e; simp [drop1] at this
      have hne_0d2 : (false, (⟨0, by omega⟩ : Fin m), (0 : Z5)) ≠ drop2 := by intro e; cases congrArg Prod.fst e
      have hne_0m1 : (false, (⟨0, by omega⟩ : Fin m), (0 : Z5)) ≠ (true, ⟨m - 1, by omega⟩, 3) := by intro e; cases congrArg Prod.fst e
      have hne_d1d2 : drop1 ≠ drop2 := by intro e; cases congrArg Prod.fst e
      have hne_d1m1 : drop1 ≠ (true, ⟨m - 1, by omega⟩, 3) := by intro e; cases congrArg Prod.fst e
      have hne_m1d2 : (true, (⟨m - 1, by omega⟩ : Fin m), (3 : Z5)) ≠ drop2 := by
        intro e; have := congrArg (fun t : Vtx m => t.2.1.val) e; simp [drop2] at this; omega
      rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hst
      · rcases hst with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact False.elim (hne_0d1 h.symm)
        · exact Or.inl rfl
        · exact False.elim (hne_d1m1 h)
        · exact False.elim (hne_d1d2 h)
      · rcases hst with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl rfl
        · exact False.elim (hne_0d1 h)
        · exact False.elim (hne_0m1 h)
        · exact False.elim (hne_0d2 h)
      · rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact False.elim (hne_0d2 h.symm)
        · exact False.elim (hne_d1d2 h.symm)
        · exact False.elim (hne_m1d2 h.symm)
        · exact Or.inl rfl
      · rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact False.elim (hne_0m1 h.symm)
        · exact False.elim (hne_d1m1 h.symm)
        · exact Or.inl rfl
        · exact False.elim (hne_m1d2 h)
  have h1 := hrep_sub _ (List.get_mem reps (i.cast hrep_len.symm))
  have h2 := hrep_sub _ (List.get_mem reps (j.cast hrep_len.symm))
  rcases hreach_eq _ _ hr with heq | ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
  · exact hij (Fin.ext (by simpa using congrArg Fin.val (nodup_get_eq hrep_nd heq)))
  · exact h2.2.1 hb
  · exact h1.2.1 ha
  · exact h2.2.2 hb
  · exact h1.2.2 ha

/-! ## The graph `J_m = H_m - U` on `10m - 3` vertices -/

def Ulist (m : Nat) (hm : 3 ≤ m) : List (Vtx m) :=
  [(false, ⟨0, by omega⟩, 3), (false, ⟨1, by omega⟩, 3), (false, ⟨2, by omega⟩, 3)]

theorem Ulist_nodup {m : Nat} (hm : 3 ≤ m) : (Ulist m hm).Nodup := by
  simp only [Ulist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
  refine ⟨?_, ?_, by intro h; exact h⟩
  · rintro (h | h) <;> (have := congrArg (fun t : Vtx m => t.2.1.val) h; simp at this)
  · intro h; have := congrArg (fun t : Vtx m => t.2.1.val) h; simp at this

theorem Ulist_sub_S0 {m : Nat} (hm : 3 ≤ m) : ∀ v ∈ Ulist m hm, v ∈ S0 m := by
  intro v hv
  simp only [Ulist, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> exact all_A3_in_S0 m _

abbrev JVtx (m : Nat) (hm : 3 ≤ m) := { v : Vtx m // v ∉ Ulist m hm }

def Jadj {m : Nat} (hm : 3 ≤ m) (u v : JVtx m hm) : Prop := Hadj m u.val v.val

def liftSub {α : Type} {p : α → Prop} (xs : List α) (h : ∀ x ∈ xs, p x) : List { x : α // p x } :=
  match xs, h with
  | [], _ => []
  | a :: rest, hall => ⟨a, hall a (by simp)⟩ :: liftSub rest (fun x hx => hall x (by simp [hx]))

theorem mem_liftSub_iff {α : Type} {p : α → Prop} (xs : List α) (h : ∀ x ∈ xs, p x) (y : { x : α // p x }) :
    y ∈ liftSub xs h ↔ y.val ∈ xs := by
  induction xs with
  | nil => simp [liftSub]
  | cons a rest ih =>
    simp only [liftSub, List.mem_cons, ih]
    constructor
    · rintro (rfl | hr); exact Or.inl rfl; exact Or.inr hr
    · rintro (heq | hr); left; exact Subtype.ext heq; exact Or.inr hr

theorem liftSub_nodup {α : Type} {p : α → Prop} (xs : List α) (h : ∀ x ∈ xs, p x) (hn : xs.Nodup) :
    (liftSub xs h).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hn
    simp only [liftSub, List.nodup_cons]
    exact ⟨fun hm => hn.1 ((mem_liftSub_iff rest _ _).mp hm), ih _ hn.2⟩

theorem liftSub_length {α : Type} {p : α → Prop} (xs : List α) (h : ∀ x ∈ xs, p x) :
    (liftSub xs h).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [liftSub, ih]

def Jlist (m : Nat) (hm : 3 ≤ m) : List (JVtx m hm) :=
  liftSub ((allVtx m).filter (fun v => decide (v ∉ Ulist m hm)))
    (fun _ hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2)

theorem mem_Jlist {m : Nat} (hm : 3 ≤ m) (v : JVtx m hm) : v ∈ Jlist m hm := by
  unfold Jlist
  rw [mem_liftSub_iff]
  exact List.mem_filter.mpr ⟨mem_allVtx v.val, decide_eq_true v.property⟩

theorem Jlist_nodup {m : Nat} (hm : 3 ≤ m) : (Jlist m hm).Nodup :=
  liftSub_nodup _ _ ((allVtx_nodup m).filter _)

theorem Jlist_length {m : Nat} (hm : 3 ≤ m) : (Jlist m hm).length = 10 * m - 3 := by
  unfold Jlist
  rw [liftSub_length]
  have h1 := filter_len_add (xs := allVtx m) (fun v => decide (v ∈ Ulist m hm))
  have h2 : (allVtx m).filter (fun v => !decide (v ∈ Ulist m hm)) =
      (allVtx m).filter (fun v => decide (v ∉ Ulist m hm)) := by
    apply List.filter_congr; intro v _; by_cases hv : v ∈ Ulist m hm <;> simp [hv]
  have h3 : ((allVtx m).filter (fun v => decide (v ∈ Ulist m hm))).length = 3 := by
    have heq : ((allVtx m).filter (fun v => decide (v ∈ Ulist m hm))).length = (Ulist m hm).length :=
      Nat.le_antisymm
        (nodup_len_le_of_subset ((allVtx_nodup m).filter _) (fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
        (nodup_len_le_of_subset (Ulist_nodup hm) (fun v hv => List.mem_filter.mpr ⟨mem_allVtx v, decide_eq_true hv⟩))
    simp only [Ulist, List.length_cons, List.length_nil] at heq; exact heq
  rw [h2, h3, allVtx_length m] at h1
  omega

theorem simple_J {m : Nat} (hm : 3 ≤ m) : SimpleG (Jadj hm) :=
  ⟨fun v => (simple_H m).1 v.val, fun _ _ h => (simple_H m).2 _ _ h⟩

theorem noncomplete_J {m : Nat} (hm : 3 ≤ m) : NoncompleteG (Jadj hm) := by
  have h1 : (false, (⟨0, by omega⟩ : Fin m), (0 : Z5)) ∉ Ulist m hm := by
    simp only [Ulist, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> (intro e; have := congrArg (fun t : Vtx m => t.2.2) e; simp at this)
  have h2 : (true, (⟨0, by omega⟩ : Fin m), (1 : Z5)) ∉ Ulist m hm := by
    simp [Ulist]
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, ?_, ?_⟩
  · intro e; cases congrArg (fun t : JVtx m hm => t.val.1) e
  intro h
  rcases h with ⟨hs, _⟩ | ⟨_, hc⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
  · cases hs
  · cases hc
  · cases hs
  · cases hs

theorem J_cross_deg_ge {m : Nat} (hm : 3 ≤ m) (v : JVtx m hm) :
    ∃ nbrs : List (JVtx m hm), nbrs.Nodup ∧ m - 3 ≤ nbrs.length ∧
      ∀ w ∈ nbrs, Jadj hm v w ∧ v.val.1 ≠ w.val.1 ∧ v.val.2.2 = w.val.2.2 := by
  let cands := (List.finRange m).map (fun j => (!v.val.1, j, v.val.2.2))
  have hcn : cands.Nodup := nodup_map_inj (List.nodup_finRange m) (fun a b h => by
    simpa using congrArg (fun t : Vtx m => t.2.1) h)
  let surv := cands.filter (fun w => decide (w ∉ Ulist m hm))
  have hsn : surv.Nodup := hcn.filter _
  have hlen : m - 3 ≤ surv.length := by
    have h1 := filter_len_add (xs := cands) (fun w => decide (w ∈ Ulist m hm))
    have h2 : cands.filter (fun w => !decide (w ∈ Ulist m hm)) = surv := by
      apply List.filter_congr; intro w _; by_cases hw : w ∈ Ulist m hm <;> simp [hw]
    have h3 : (cands.filter (fun w => decide (w ∈ Ulist m hm))).length ≤ (Ulist m hm).length :=
      nodup_len_le_of_subset (hcn.filter _) (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2)
    rw [h2] at h1
    have hcl : cands.length = m := by simp [cands]
    have hul : (Ulist m hm).length = 3 := by simp [Ulist]
    change (cands.filter (fun w => decide (w ∈ Ulist m hm))).length + surv.length = cands.length at h1
    omega
  let nbrs : List (JVtx m hm) := liftSub surv (fun _ hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2)
  refine ⟨nbrs, liftSub_nodup _ _ hsn, by rw [liftSub_length]; exact hlen, ?_⟩
  intro w hw
  have hws : w.val ∈ surv := (mem_liftSub_iff surv _ w).mp hw
  rcases List.mem_map.mp (List.mem_filter.mp hws).1 with ⟨j, _, hj⟩
  have h1 : w.val.1 = !v.val.1 := congrArg Prod.fst hj.symm
  have h2 : w.val.2.2 = v.val.2.2 := by simpa using congrArg (fun t : Vtx m => t.2.2) hj.symm
  exact ⟨Or.inr (Or.inl ⟨by rw [h1]; cases v.val.1 <;> decide, h2.symm⟩),
    by rw [h1]; cases v.val.1 <;> decide, h2.symm⟩

/-- Helper: Choice I/II palettes on side `A` induce NO internal edges on `A`. -/
private theorem choice_no_edge_A {m : Nat} (hm : 5 ≤ m) (hodd : m % 2 = 1)
    {i : Fin m} {x c1 c2 : Z5}
    (hpal : (c1 = x + 1 ∧ c2 = x + 2) ∨ (c1 = x - 2 ∧ c2 = x - 1))
    {a b : Fin m} {ca cb : Z5}
    (hca : ca = if fwdDist m i a = 0 then x else if fwdDist m i a % 2 = 1 then c1 else c2)
    (hcb : cb = if fwdDist m i b = 0 then x else if fwdDist m i b % 2 = 1 then c1 else c2)
    (hne : a ≠ b) : ¬ Hadj m (false, a, ca) (false, b, cb) := by
  have h1 := fwdDist_pos_lt (i := i) (j := a)
  have h2 := fwdDist_pos_lt (i := i) (j := b)
  have hdist_diff : ∀ {p q : Fin m}, p ≠ q → p ≠ i → q ≠ i →
      fwdDist m i p ≠ fwdDist m i q := by
    intro p q hpq _ _ heq
    apply hpq; apply Fin.ext
    by_cases h1' : i.val ≤ p.val <;> by_cases h2' : i.val ≤ q.val
    · rw [fwdDist_eq_of_le h1', fwdDist_eq_of_le h2'] at heq; omega
    · rw [fwdDist_eq_of_le h1', fwdDist_eq_of_gt (by omega)] at heq; omega
    · rw [fwdDist_eq_of_gt (by omega), fwdDist_eq_of_le h2'] at heq; omega
    · rw [fwdDist_eq_of_gt (by omega), fwdDist_eq_of_gt (by omega)] at heq; omega
  have hstep_par : ∀ {p q : Fin m}, p ≠ i → q ≠ i → fwdDist m p q = 1 →
      fwdDist m i p % 2 ≠ fwdDist m i q % 2 := by
    intro p q hpi hqi h1'
    have hq_eq : q.val = (p.val + 1) % m := (fwdDist_one_iff (by omega)).mp h1'
    have hd_succ : fwdDist m i q = fwdDist m i p + 1 := by
      have hp1 := fwdDist_pos_lt (fun e => hpi e.symm)
      have hq1 := fwdDist_pos_lt (fun e => hqi e.symm)
      by_cases hlt : p.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hq_eq
        by_cases hle : i.val ≤ p.val
        · rw [fwdDist_eq_of_le hle, fwdDist_eq_of_le (by omega)]; omega
        · rw [fwdDist_eq_of_gt (by omega)]
          by_cases hle2 : i.val ≤ q.val
          · have : q.val = i.val := by omega
            exact False.elim (hqi (Fin.ext this))
          · rw [fwdDist_eq_of_gt (by omega)]; omega
      · have hp_end : p.val = m - 1 := by omega
        rw [show p.val + 1 = m by omega, Nat.mod_self] at hq_eq
        have hi_pos : 0 < i.val := Classical.byContradiction (fun h0 => hqi (Fin.ext (by omega)))
        rw [fwdDist_eq_of_le (show i.val ≤ p.val by omega), fwdDist_eq_of_gt (show q.val < i.val by omega)]; omega
    omega
  have hno_eq : ∀ {c : Z5}, (c = c1 ∨ c = c2) → c ≠ x := by
    rcases hpal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro c hc; exact (by decide : ∀ z c : Z5, (c = z + 1 ∨ c = z + 2) → c ≠ z) x c hc
    · intro c hc; exact (by decide : ∀ z c : Z5, (c = z - 2 ∨ c = z - 1) → c ≠ z) x c hc
  have hno_self_r3 : ∀ c : Z5, c ≠ c + 2 := by decide
  have hc12 : c1 ≠ c2 := by
    rcases hpal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (by decide : ∀ z : Z5, z + 1 ≠ z + 2) x
    · exact (by decide : ∀ z : Z5, z - 2 ≠ z - 1) x
  have hno_r3_I : c1 = x + 1 → c2 = x + 2 →
      (c1 ≠ x + 2 ∧ x ≠ c1 + 2 ∧ c2 ≠ c1 + 2 ∧ c1 ≠ c2 + 2 ∧ x ≠ c2 + 2) := by
    intro h1' h2'; subst h1'; subst h2'
    exact (by decide : ∀ z : Z5, z + 1 ≠ z + 2 ∧ z ≠ z + 1 + 2 ∧ z + 2 ≠ z + 1 + 2 ∧ z + 1 ≠ z + 2 + 2 ∧ z ≠ z + 2 + 2) x
  have hno_r3_II : c1 = x - 2 → c2 = x - 1 →
      (c1 ≠ x + 2 ∧ x ≠ c2 + 2 ∧ c2 ≠ c1 + 2 ∧ c1 ≠ c2 + 2 ∧ c2 ≠ x + 2) := by
    intro h1' h2'; subst h1'; subst h2'
    exact (by decide : ∀ z : Z5, z - 2 ≠ z + 2 ∧ z ≠ z - 1 + 2 ∧ z - 1 ≠ z - 2 + 2 ∧ z - 2 ≠ z - 1 + 2 ∧ z - 1 ≠ z + 2) x
  intro he
  rcases he with ⟨_, hp, _⟩ | ⟨hs, _⟩ | ⟨_, hcon, hc⟩ | ⟨_, _, h3⟩
  · exact hne hp
  · exact hs rfl
  · change ca = cb at hc
    by_cases ha : a = i
    · have hbpos := (h2 (fun e => hne (ha.trans e))).1
      rw [ha, fwdDist_self] at hca; simp only [↓reduceIte] at hca
      simp only [show fwdDist m i b ≠ 0 by omega, ↓reduceIte] at hcb
      by_cases hbp : fwdDist m i b % 2 = 1 <;> simp only [hbp, ↓reduceIte] at hcb
      · exact hno_eq (Or.inl rfl) (show c1 = x by rw [← hcb, ← hc, hca])
      · exact hno_eq (Or.inr rfl) (show c2 = x by rw [← hcb, ← hc, hca])
    · by_cases hb : b = i
      · have hapos := (h1 (fun e => ha e.symm)).1
        rw [hb, fwdDist_self] at hcb; simp only [↓reduceIte] at hcb
        simp only [show fwdDist m i a ≠ 0 by omega, ↓reduceIte] at hca
        by_cases hap : fwdDist m i a % 2 = 1 <;> simp only [hap, ↓reduceIte] at hca
        · exact hno_eq (Or.inl rfl) (show c1 = x by rw [← hca, hc, hcb])
        · exact hno_eq (Or.inr rfl) (show c2 = x by rw [← hca, hc, hcb])
      · have hapos := (h1 (fun e => ha e.symm)).1; have hbpos := (h2 (fun e => hb e.symm)).1
        have hda : fwdDist m i a ≠ 0 := by omega
        have hdb : fwdDist m i b ≠ 0 := by omega
        simp only [hda, hdb, ↓reduceIte] at hca hcb
        have hpar : fwdDist m i a % 2 ≠ fwdDist m i b % 2 := by
          rcases hcon with h' | h'
          · exact hstep_par ha hb h'
          · exact (hstep_par hb ha h').symm
        by_cases hap : fwdDist m i a % 2 = 1 <;> by_cases hbp : fwdDist m i b % 2 = 1
        · omega
        · simp only [hap, hbp, ↓reduceIte] at hca hcb; exact hc12 (by rw [← hca, ← hcb]; exact hc)
        · simp only [hap, hbp, ↓reduceIte] at hca hcb; exact hc12 (by rw [← hcb, ← hca]; exact hc.symm)
        · omega
  · have hcheck : ∀ {p q : Fin m} {cp cq : Z5},
        p ≠ q →
        cp = (if fwdDist m i p = 0 then x else if fwdDist m i p % 2 = 1 then c1 else c2) →
        cq = (if fwdDist m i q = 0 then x else if fwdDist m i q % 2 = 1 then c1 else c2) →
        fwdDist m p q % 2 = 1 → cq = cp + 2 → False := by
      intro p q cp cq hpq hcp hcq hfo hcol
      by_cases hpi : p = i
      · have hqpos := (fwdDist_pos_lt (fun e => hpq (hpi.trans e))).1
        rw [hpi, fwdDist_self] at hcp; simp only [↓reduceIte] at hcp
        have hfo' : fwdDist m i q % 2 = 1 := by rwa [← hpi]
        simp only [show fwdDist m i q ≠ 0 by omega, hfo', ↓reduceIte] at hcq
        rcases hpal with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact (hno_r3_I hp1 hp2).1 (by rw [← hcq, hcol, hcp])
        · exact (hno_r3_II hp1 hp2).1 (by rw [← hcq, hcol, hcp])
      · by_cases hqi : q = i
        · have hppos := (fwdDist_pos_lt (fun e => hpi e.symm)).1
          rw [hqi, fwdDist_self] at hcq; simp only [↓reduceIte] at hcq
          simp only [show fwdDist m i p ≠ 0 by omega] at hcp
          have hfo' : fwdDist m p i % 2 = 1 := by rwa [← hqi]
          have hfip : fwdDist m i p % 2 = 0 := (fwdDist_odd_flip hodd hpi).mp hfo'
          simp only [hfip, (by decide : (0 : Nat) ≠ 1), ↓reduceIte] at hcp
          rcases hpal with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · exact (hno_r3_I hp1 hp2).2.2.2.2 (by rw [← hcq, hcol, hcp])
          · exact (hno_r3_II hp1 hp2).2.1 (by rw [← hcq, hcol, hcp])
        · have hppos := (fwdDist_pos_lt (fun e => hpi e.symm)).1
          have hqpos := (fwdDist_pos_lt (fun e => hqi e.symm)).1
          simp only [show fwdDist m i p ≠ 0 by omega, show fwdDist m i q ≠ 0 by omega, ↓reduceIte] at hcp hcq
          by_cases hpp : fwdDist m i p % 2 = 1 <;> by_cases hqp : fwdDist m i q % 2 = 1
          · simp only [hpp, hqp, ↓reduceIte] at hcp hcq
            exact hno_self_r3 c1 (by rw [hcp, hcq] at hcol; exact hcol)
          · simp only [hpp, hqp, ↓reduceIte] at hcp hcq
            rcases hpal with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · exact (hno_r3_I hp1 hp2).2.2.1 (by rw [← hcq, hcol, hcp])
            · exact (hno_r3_II hp1 hp2).2.2.1 (by rw [← hcq, hcol, hcp])
          · simp only [hpp, hqp, ↓reduceIte] at hcp hcq
            rcases hpal with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
            · exact (hno_r3_I hp1 hp2).2.2.2.1 (by rw [← hcq, hcol, hcp])
            · exact (hno_r3_II hp1 hp2).2.2.2.1 (by rw [← hcq, hcol, hcp])
          · simp only [hpp, hqp, ↓reduceIte] at hcp hcq
            exact hno_self_r3 c2 (by rw [hcp, hcq] at hcol; exact hcol)
    rcases h3 with ⟨hf, hc⟩ | ⟨hf, hc⟩
    · exact hcheck hne hca hcb hf (by simpa [shift3] using hc)
    · exact hcheck hne.symm hcb hca hf (by simpa [shift3] using hc)

/-- Every surviving cross edge in `J_m` is indispensable for 4-toughness. -/
theorem cross_edge_indispensable {m : Nat} (hm : 5 ≤ m) (hodd : m % 2 = 1)
    {u v : JVtx m (by omega)} (hcross : u.val.1 ≠ v.val.1 ∧ u.val.2.2 = v.val.2.2) :
    ¬ ToughG (delEdgeG (Jadj (by omega)) u v) 4 1 := by
  have hm3 : 3 ≤ m := by omega
  have hmain : ∀ (i j : Fin m) (x : Z5)
      (huU : (false, i, x) ∉ Ulist m hm3) (hvU : (true, j, x) ∉ Ulist m hm3),
      ¬ ToughG (delEdgeG (Jadj hm3) ⟨(false, i, x), huU⟩ ⟨(true, j, x), hvU⟩) 4 1 := by
    intro i j x huU hvU ht
    let useI : Bool := decide (x + 1 ≠ (3 : Z5) ∧ x + 2 ≠ (3 : Z5))
    let cA1 : Z5 := if useI then x + 1 else x - 2
    let cA2 : Z5 := if useI then x + 2 else x - 1
    let cB1 : Z5 := if useI then x - 1 else x + 2
    let cB2 : Z5 := if useI then x - 2 else x + 1
    have hpalA : (cA1 = x + 1 ∧ cA2 = x + 2) ∨ (cA1 = x - 2 ∧ cA2 = x - 1) := by
      cases hu : useI <;> simp [cA1, cA2, hu]
    have hpalB : (cB1 = -((-x) + 1) ∧ cB2 = -((-x) + 2)) ∨
        (cB1 = -((-x) - 2) ∧ cB2 = -((-x) - 1)) := by
      cases hu : useI
      · right; simp only [cB1, cB2, hu, Bool.false_eq_true, ↓reduceIte]
        exact (by decide : ∀ z : Z5, z + 2 = -(-z - 2) ∧ z + 1 = -(-z - 1)) x
      · left; simp only [cB1, cB2, hu, ↓reduceIte]
        exact (by decide : ∀ z : Z5, z - 1 = -(-z + 1) ∧ z - 2 = -(-z + 2)) x
    have hno3 : cA1 ≠ 3 ∧ cA2 ≠ 3 := by
      by_cases hI : x + 1 ≠ (3 : Z5) ∧ x + 2 ≠ (3 : Z5)
      · simp [useI, cA1, cA2, hI]
      · simp only [useI, hI, decide_false, Bool.false_eq_true, ↓reduceIte, cA1, cA2]
        exact (by decide : ∀ z : Z5, ¬(z + 1 ≠ 3 ∧ z + 2 ≠ 3) → z - 2 ≠ 3 ∧ z - 1 ≠ 3) x hI
    have hcA_ne : cA1 ≠ x ∧ cA2 ≠ x := by
      rcases hpalA with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact (by decide : ∀ z : Z5, z + 1 ≠ z ∧ z + 2 ≠ z) x
      · rw [h1, h2]; exact (by decide : ∀ z : Z5, z - 2 ≠ z ∧ z - 1 ≠ z) x
    have hcB_ne : cB1 ≠ x ∧ cB2 ≠ x := by
      rcases hpalB with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact (by decide : ∀ z : Z5, -(-z + 1) ≠ z ∧ -(-z + 2) ≠ z) x
      · rw [h1, h2]; exact (by decide : ∀ z : Z5, -(-z - 2) ≠ z ∧ -(-z - 1) ≠ z) x
    have hdisj_AB : ∀ a ∈ [cA1, cA2], ∀ b ∈ [cB1, cB2], a ≠ b := by
      cases hu : useI <;> simp only [cA1, cA2, cB1, cB2, hu, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false]
      · exact (by decide : ∀ z : Z5, ∀ a, (a = z - 2 ∨ a = z - 1) → ∀ b, (b = z + 2 ∨ b = z + 1) → a ≠ b) x
      · exact (by decide : ∀ z : Z5, ∀ a, (a = z + 1 ∨ a = z + 2) → ∀ b, (b = z - 1 ∨ b = z - 2) → a ≠ b) x
    let colA : Fin m → Z5 := fun a => if fwdDist m i a = 0 then x else if fwdDist m i a % 2 = 1 then cA1 else cA2
    let colB : Fin m → Z5 := fun b => if fwdDist m j b = 0 then x else if fwdDist m j b % 2 = 1 then cB1 else cB2
    have hAU : ∀ a : Fin m, (false, a, colA a) ∉ Ulist m hm3 := by
      intro a hm'
      by_cases hai : a = i
      · subst hai; simp [colA, fwdDist_self] at hm'; exact huU hm'
      · have hne0 : fwdDist m i a ≠ 0 := by have := (fwdDist_pos_lt (fun e => hai e.symm)).1; omega
        have hc3 : colA a = 3 := by
          simp only [Ulist, List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with h | h | h <;> exact congrArg (fun t : Vtx m => t.2.2) h
        simp only [colA, hne0, ↓reduceIte] at hc3
        by_cases hp : fwdDist m i a % 2 = 1 <;> simp only [hp, ↓reduceIte] at hc3
        · exact hno3.1 hc3
        · exact hno3.2 hc3
    have hBU : ∀ b : Fin m, (true, b, colB b) ∉ Ulist m hm3 := fun b hm' => by
      simp [Ulist] at hm'
    let listA : List (JVtx m hm3) := (List.finRange m).map (fun a => ⟨(false, a, colA a), hAU a⟩)
    let listB : List (JVtx m hm3) := (List.finRange m).map (fun b => ⟨(true, b, colB b), hBU b⟩)
    let R : List (JVtx m hm3) := listA ++ listB
    have hRn : R.Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_map_inj (List.nodup_finRange m) (fun a b h => by
          simpa using congrArg (fun t : JVtx m hm3 => t.val.2.1) h),
        nodup_map_inj (List.nodup_finRange m) (fun a b h => by
          simpa using congrArg (fun t : JVtx m hm3 => t.val.2.1) h), ?_⟩
      intro p hp q hq heq; subst heq
      rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨b, _, hb⟩
      have : true = false := congrArg (fun t : JVtx m hm3 => t.val.1) hb
      cases this
    have hRlen : R.length = 2 * m := by simp [R, listA, listB]; omega
    let S := (Jlist m hm3).filter (fun w => decide (w ∉ R))
    have hSn : S.Nodup := (Jlist_nodup hm3).filter _
    have hSlen : S.length = 8 * m - 3 := by
      have h1 := filter_len_add (xs := Jlist m hm3) (fun w => decide (w ∈ R))
      have h2 : (Jlist m hm3).filter (fun w => !decide (w ∈ R)) = S := by
        apply List.filter_congr; intro w _; by_cases hw : w ∈ R <;> simp [hw]
      have h3 : ((Jlist m hm3).filter (fun w => decide (w ∈ R))).length = R.length :=
        Nat.le_antisymm
          (nodup_len_le_of_subset ((Jlist_nodup hm3).filter _) (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2))
          (nodup_len_le_of_subset hRn (fun w hw => List.mem_filter.mpr ⟨mem_Jlist hm3 w, decide_eq_true hw⟩))
      rw [h2, h3, Jlist_length hm3, hRlen] at h1; omega
    let uJ : JVtx m hm3 := ⟨(false, i, x), huU⟩
    let vJ : JVtx m hm3 := ⟨(true, j, x), hvU⟩
    have hno_del : ∀ p ∈ R, ∀ q ∈ R, ¬ delEdgeG (Jadj hm3) uJ vJ p q := by
      intro p hp q hq ⟨hadj, hne_e⟩
      rcases List.mem_append.mp hp with hpA | hpB <;> rcases List.mem_append.mp hq with hqA | hqB
      · rcases List.mem_map.mp hpA with ⟨a, _, rfl⟩
        rcases List.mem_map.mp hqA with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun e => by subst e; exact (simple_H m).1 _ hadj
        exact choice_no_edge_A hm hodd hpalA rfl rfl hab hadj
      · rcases List.mem_map.mp hpA with ⟨a, _, rfl⟩
        rcases List.mem_map.mp hqB with ⟨b, _, rfl⟩
        rcases hadj with ⟨hs, _⟩ | ⟨_, hce⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
        · cases hs
        · simp only at hce
          by_cases hai : a = i <;> by_cases hbj : b = j
          · subst hai; subst hbj
            apply hne_e; left
            constructor <;> apply Subtype.ext <;> simp [uJ, vJ, colA, colB, fwdDist_self]
          · subst hai; simp [colA, fwdDist_self] at hce
            have hdb : fwdDist m j b ≠ 0 := by have := (fwdDist_pos_lt (fun e => hbj e.symm)).1; omega
            simp only [colB, hdb, ↓reduceIte] at hce
            by_cases hpb : fwdDist m j b % 2 = 1 <;> simp only [hpb, ↓reduceIte] at hce
            · exact hcB_ne.1 hce.symm
            · exact hcB_ne.2 hce.symm
          · subst hbj; simp [colB, fwdDist_self] at hce
            have hda : fwdDist m i a ≠ 0 := by have := (fwdDist_pos_lt (fun e => hai e.symm)).1; omega
            simp only [colA, hda, ↓reduceIte] at hce
            by_cases hpa : fwdDist m i a % 2 = 1 <;> simp only [hpa, ↓reduceIte] at hce
            · exact hcA_ne.1 hce
            · exact hcA_ne.2 hce
          · have hda : fwdDist m i a ≠ 0 := by have := (fwdDist_pos_lt (fun e => hai e.symm)).1; omega
            have hdb : fwdDist m j b ≠ 0 := by have := (fwdDist_pos_lt (fun e => hbj e.symm)).1; omega
            simp only [colA, colB, hda, hdb, ↓reduceIte] at hce
            by_cases hpa : fwdDist m i a % 2 = 1 <;> by_cases hpb : fwdDist m j b % 2 = 1 <;>
              simp only [hpa, hpb, ↓reduceIte] at hce
            · exact hdisj_AB cA1 (by simp) cB1 (by simp) hce
            · exact hdisj_AB cA1 (by simp) cB2 (by simp) hce
            · exact hdisj_AB cA2 (by simp) cB1 (by simp) hce
            · exact hdisj_AB cA2 (by simp) cB2 (by simp) hce
        · cases hs
        · cases hs
      · rcases List.mem_map.mp hpB with ⟨b, _, rfl⟩
        rcases List.mem_map.mp hqA with ⟨a, _, rfl⟩
        rcases hadj with ⟨hs, _⟩ | ⟨_, hce⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
        · cases hs
        · simp only at hce
          by_cases hai : a = i <;> by_cases hbj : b = j
          · subst hai; subst hbj
            apply hne_e; right
            constructor <;> apply Subtype.ext <;> simp [uJ, vJ, colA, colB, fwdDist_self]
          · subst hai; simp [colA, fwdDist_self] at hce
            have hdb : fwdDist m j b ≠ 0 := by have := (fwdDist_pos_lt (fun e => hbj e.symm)).1; omega
            simp only [colB, hdb, ↓reduceIte] at hce
            by_cases hpb : fwdDist m j b % 2 = 1 <;> simp only [hpb, ↓reduceIte] at hce
            · exact hcB_ne.1 hce
            · exact hcB_ne.2 hce
          · subst hbj; simp [colB, fwdDist_self] at hce
            have hda : fwdDist m i a ≠ 0 := by have := (fwdDist_pos_lt (fun e => hai e.symm)).1; omega
            simp only [colA, hda, ↓reduceIte] at hce
            by_cases hpa : fwdDist m i a % 2 = 1 <;> simp only [hpa, ↓reduceIte] at hce
            · exact hcA_ne.1 hce.symm
            · exact hcA_ne.2 hce.symm
          · have hda : fwdDist m i a ≠ 0 := by have := (fwdDist_pos_lt (fun e => hai e.symm)).1; omega
            have hdb : fwdDist m j b ≠ 0 := by have := (fwdDist_pos_lt (fun e => hbj e.symm)).1; omega
            simp only [colA, colB, hda, hdb, ↓reduceIte] at hce
            by_cases hpa : fwdDist m i a % 2 = 1 <;> by_cases hpb : fwdDist m j b % 2 = 1 <;>
              simp only [hpa, hpb, ↓reduceIte] at hce
            · exact hdisj_AB cA1 (by simp) cB1 (by simp) hce.symm
            · exact hdisj_AB cA1 (by simp) cB2 (by simp) hce.symm
            · exact hdisj_AB cA2 (by simp) cB1 (by simp) hce.symm
            · exact hdisj_AB cA2 (by simp) cB2 (by simp) hce.symm
        · cases hs
        · cases hs
      · rcases List.mem_map.mp hpB with ⟨a, _, rfl⟩
        rcases List.mem_map.mp hqB with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun e => by subst e; exact (simple_H m).1 _ hadj
        have hpalA' : (-cB1 = (-x) + 1 ∧ -cB2 = (-x) + 2) ∨ (-cB1 = (-x) - 2 ∧ -cB2 = (-x) - 1) := by
          rcases hpalB with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [h1, h2]
            exact (by decide : ∀ z : Z5, -(-(-z + 1)) = -z + 1 ∧ -(-(-z + 2)) = -z + 2) x
          · right; rw [h1, h2]
            exact (by decide : ∀ z : Z5, -(-(-z - 2)) = -z - 2 ∧ -(-(-z - 1)) = -z - 1) x
        have hca' : -(colB a) = if fwdDist m j a = 0 then -x else if fwdDist m j a % 2 = 1 then -cB1 else -cB2 := by
          dsimp [colB]
          by_cases h0 : fwdDist m j a = 0 <;> by_cases h1 : fwdDist m j a % 2 = 1 <;> simp [h0, h1]
        have hcb' : -(colB b) = if fwdDist m j b = 0 then -x else if fwdDist m j b % 2 = 1 then -cB1 else -cB2 := by
          dsimp [colB]
          by_cases h0 : fwdDist m j b = 0 <;> by_cases h1 : fwdDist m j b % 2 = 1 <;> simp [h0, h1]
        apply choice_no_edge_A hm hodd hpalA' hca' hcb' hab
        rw [← flipV_adj]
        change Hadj m (true, a, -(-colB a)) (true, b, -(-colB b))
        simp only [(by decide : ∀ z : Z5, -(-z) = z)]
        exact hadj
    have hnotS : ∀ w : JVtx m hm3, w ∉ S ↔ w ∈ R := fun w => by simp [S, mem_Jlist]
    have ha : AtLeastG (delEdgeG (Jadj hm3) uJ vJ) S (2 * m) := by
      refine ⟨fun k => R.get (k.cast hRlen.symm), fun k => (hnotS _).mpr (List.get_mem _ _), ?_⟩
      intro p q hpq hr
      have heq : ∀ a b, ReachG (delEdgeG (Jadj hm3) uJ vJ) S a b → a = b := by
        intro a b hrr; induction hrr with
        | refl _ => rfl
        | @step w y h1 he hw ih =>
          exact False.elim (hno_del w ((hnotS _).mp h1.live.2) y ((hnotS _).mp hw) he)
      exact hpq (Fin.ext (by simpa using congrArg Fin.val (nodup_get_eq hRn (heq _ _ hr))))
    have hbd := ht S hSn (2 * m) (by omega) ha
    omega
  rcases u with ⟨⟨su, i, xu⟩, huU⟩; rcases v with ⟨⟨sv, j, xv⟩, hvU⟩
  simp only at hcross
  cases su <;> cases sv
  · exact False.elim (hcross.1 rfl)
  · rcases hcross with ⟨_, rfl⟩
    exact hmain i j xu huU hvU
  · rcases hcross with ⟨_, rfl⟩
    intro ht
    have hsym : ∀ a b, delEdgeG (Jadj hm3) ⟨(true, i, xu), huU⟩ ⟨(false, j, xu), hvU⟩ a b ↔
        delEdgeG (Jadj hm3) ⟨(false, j, xu), hvU⟩ ⟨(true, i, xu), huU⟩ a b := by
      intro a b; simp [delEdgeG, or_comm]
    exact hmain j i xu hvU huU (fun X hXn k hk ⟨r, hr, hsep⟩ =>
      ht X hXn k hk ⟨r, hr, fun p q hpq h => hsep p q hpq (h.mono_graph (fun a b => (hsym a b).mp))⟩)
  · exact False.elim (hcross.1 rfl)

end FixedFour
