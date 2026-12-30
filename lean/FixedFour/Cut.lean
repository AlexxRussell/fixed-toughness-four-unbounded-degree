module
public import FixedFour.CutBase

/-! Main cut lower bound `|S| >= 4c + 3` for every cut `S` of `H_m` leaving
    `c >= 2` components (odd `m >= 301`), matching `fixed-four.md` Section 2. -/
@[expose] public section
namespace FixedFour

/-! ## Small structural helpers on components and palettes -/

private def compSize {m : Nat} (cs : List (List (Vtx m))) (p : Bool × Fin m) : Nat :=
  match cs.find? (fun C => decide (p ∈ posSet C)) with
  | some C => (posSet C).length
  | none => 0

private def isSinglePos {m : Nat} (cs : List (List (Vtx m))) (s : Bool) (i : Fin m) : Bool :=
  cs.any (fun C => (posSet C).length == 1 && decide ((s, i) ∈ posSet C))

private def isMkPos {m : Nat} (R : List (Vtx m)) (cs : List (List (Vtx m))) (p : Bool × Fin m) : Bool :=
  cs.any (fun C => decide (p ∈ posSet C) && isMarked R C)

private def singCol {m : Nat} (R : List (Vtx m)) (cs : List (List (Vtx m))) (s : Bool) : List Z5 :=
  (List.finRange 5).filter (fun x =>
    cs.any (fun C => (posSet C).length == 1 && (posSet C).any (fun p => p.1 == s && decide (x ∈ posPal R p.1 p.2))))

private def posVal {m : Nat} (R : List (Vtx m)) (cs : List (List (Vtx m))) (p : Bool × Fin m) : Int :=
  if posD R p.1 p.2 = 0 then 30
  else 30 - 6 * (posD R p.1 p.2 : Int) - charge6 (compSize cs p)

private def hybVal {m : Nat} (R : List (Vtx m)) (cs : List (List (Vtx m))) (p : Bool × Fin m) : Int :=
  if posD R p.1 p.2 = 0 then 30
  else if isMkPos R cs p then 30 - 6 * (posD R p.1 p.2 : Int)
  else 30 - 6 * (posD R p.1 p.2 : Int) - charge6 (compSize cs p)

private theorem pos_uniq_comp {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {C₁ C₂ : List (Vtx m)} (h1 : C₁ ∈ cs) (h2 : C₂ ∈ cs)
    {p : Bool × Fin m} (hp1 : p ∈ posSet C₁) (hp2 : p ∈ posSet C₂) : C₁ = C₂ := by
  obtain ⟨x, hx⟩ := (mem_posSet_iff C₁ p).mp hp1
  obtain ⟨y, hy⟩ := (mem_posSet_iff C₂ p).mp hp2
  by_cases hxy : x = y
  · exact pairwise_eq_of_mem hpw h1 h2 hx (hxy ▸ hy)
  · exact pairwise_eq_of_mem hpw h1 h2
      (hclo C₁ h1 _ hx _ (hsub C₂ h2 _ hy) (Or.inl ⟨rfl, rfl, hxy⟩)) hy

private theorem z5_nodup4 : ∀ x : Z5, ([x, x + 1, x + 2, x + 4] : List Z5).Nodup := by decide

private theorem mem_three_uniq {a1 a2 a3 p q r y : Z5}
    (hp : p = a1 ∨ p = a2 ∨ p = a3) (hq : q = a1 ∨ q = a2 ∨ q = a3)
    (hr : r = a1 ∨ r = a2 ∨ r = a3) (hy : y = a1 ∨ y = a2 ∨ y = a3)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hyp : y ≠ p) (hyq : y ≠ q) : y = r := by
  apply Classical.byContradiction; intro hyr
  have hnd : ([p, q, r, y] : List Z5).Nodup := by
    simp [hpq, hrp.symm, hrq.symm, hyp.symm, hyq.symm, Ne.symm hyr]
  have hle := nodup_len_le_of_subset (ys := [a1, a2, a3]) hnd (fun z hz => by
    simp at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  simp at hle

private theorem mem_three_cover {a1 a2 a3 p q r x : Z5}
    (hp : p = a1 ∨ p = a2 ∨ p = a3) (hq : q = a1 ∨ q = a2 ∨ q = a3)
    (hr : r = a1 ∨ r = a2 ∨ r = a3) (hx : x = a1 ∨ x = a2 ∨ x = a3)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) : x = p ∨ x = q ∨ x = r := by
  by_cases h1 : x = p; exact .inl h1
  by_cases h2 : x = q; exact .inr (.inl h2)
  exact .inr (.inr (mem_three_uniq hp hq hr hx hpq hrp hrq h1 h2))

private theorem int_sum_ite_const {α : Type} (xs : List α) (p : α → Bool) (c : Int) :
    (xs.map (fun x => if p x then c else 0)).sum = ((xs.filter p).length : Int) * c := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p a
    · simp
    · simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

private theorem charge6_le_12 {s : Nat} (hs : 2 ≤ s) : charge6 s ≤ 12 := by
  unfold charge6
  split
  · omega
  · split <;> omega

private theorem charge6_eq_8 {s : Nat} (hs : 3 ≤ s) : charge6 s = 8 := by
  unfold charge6
  split
  · omega
  · split
    · omega
    · rfl

private theorem pos_all_in_comp {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    {C : List (Vtx m)} (hC : C ∈ cs) {p : Bool × Fin m} (hp : p ∈ posSet C)
    {x : Z5} (hx : x ∈ posPal R p.1 p.2) : (p.1, p.2, x) ∈ C := by
  let _ := hsub
  obtain ⟨y, hy⟩ := (mem_posSet_iff C p).mp hp
  by_cases hxy : y = x
  · rwa [← hxy]
  · exact hclo C hC _ hy _ ((mem_posPal_iff R p.1 p.2 x).mp hx) (Or.inl ⟨rfl, rfl, hxy⟩)

private theorem occ_has_comp {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (p : Bool × Fin m) (hpos : 0 < posD R p.1 p.2) :
    ∃ C ∈ cs, p ∈ posSet C := by
  cases hp : posPal R p.1 p.2 with
  | nil => simp [posD, hp] at hpos
  | cons x _ =>
    obtain ⟨C, hC, hxC⟩ := hcov (p.1, p.2, x) ((mem_posPal_iff R p.1 p.2 x).mp (by rw [hp]; simp))
    exact ⟨C, hC, (mem_posSet_iff C p).mpr ⟨x, hxC⟩⟩

private theorem comp_pos_occ {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    {C : List (Vtx m)} (hC : C ∈ cs) {p : Bool × Fin m} (hp : p ∈ posSet C) :
    0 < posD R p.1 p.2 := by
  obtain ⟨x, hx⟩ := (mem_posSet_iff C p).mp hp
  exact List.length_pos_of_mem ((mem_posPal_iff R p.1 p.2 x).mpr (hsub C hC _ hx))

private theorem compSize_eq {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {C : List (Vtx m)} (hC : C ∈ cs) {p : Bool × Fin m} (hp : p ∈ posSet C) :
    compSize cs p = (posSet C).length := by
  unfold compSize
  cases hf : cs.find? (fun D => decide (p ∈ posSet D)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf C hC
    simp [hp] at hnone
  | some D =>
    have hDm : D ∈ cs := List.mem_of_find?_eq_some hf
    have hpD : p ∈ posSet D := decide_eq_true_eq.mp (List.find?_some (p := fun D => decide (p ∈ posSet D)) hf)
    have hDC := pos_uniq_comp hsub hclo hpw hDm hC hpD hp
    subst hDC; rfl

private theorem isSinglePos_iff {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (_hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (_hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (_hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    (s : Bool) (i : Fin m) :
    isSinglePos cs s i = true ↔ ∃ C ∈ cs, (posSet C).length = 1 ∧ (s, i) ∈ posSet C := by
  simp only [isSinglePos, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem isSinglePos_compSize {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i : Fin m} (hS : isSinglePos cs s i = true) :
    compSize cs (s, i) = 1 ∧ 0 < posD R s i := by
  obtain ⟨C, hC, h1, hp⟩ := (isSinglePos_iff hsub hclo hpw s i).mp hS
  exact ⟨by rw [compSize_eq hsub hclo hpw hC hp, h1], comp_pos_occ hsub hC hp⟩

private theorem isSinglePos_eq_false_of_empty {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i : Fin m} (h0 : posD R s i = 0) : isSinglePos cs s i = false := by
  cases hs : isSinglePos cs s i
  · rfl
  · have hpos := (isSinglePos_compSize hsub hclo hpw hs).2; omega

private theorem isMkPos_iff {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {C : List (Vtx m)} (hC : C ∈ cs) {p : Bool × Fin m} (hp : p ∈ posSet C) :
    isMkPos R cs p = isMarked R C := by
  cases hm : isMarked R C
  · cases h : isMkPos R cs p
    · rfl
    · simp only [isMkPos, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨D, hD, hpD, hmkD⟩ := h
      have hDC := pos_uniq_comp hsub hclo hpw hD hC hpD hp
      subst hDC; rw [hm] at hmkD; cases hmkD
  · simp only [isMkPos, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨C, hC, hp, hm⟩

private theorem mem_singCol_iff {m : Nat} (R : List (Vtx m)) (cs : List (List (Vtx m))) (s : Bool) (x : Z5) :
    x ∈ singCol R cs s ↔
      ∃ C ∈ cs, (posSet C).length = 1 ∧ ∃ p ∈ posSet C, p.1 = s ∧ x ∈ posPal R p.1 p.2 := by
  simp only [singCol, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem singCol_nodup {m : Nat} (R : List (Vtx m)) (cs : List (List (Vtx m))) (s : Bool) :
    (singCol R cs s).Nodup := (List.nodup_finRange 5).filter _

private theorem pal_sub_singCol {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i : Fin m} (hS : isSinglePos cs s i = true)
    {x : Z5} (hx : x ∈ posPal R s i) : x ∈ singCol R cs s := by
  obtain ⟨C, hC, h1, hp⟩ := (isSinglePos_iff hsub hclo hpw s i).mp hS
  exact (mem_singCol_iff R cs s x).mpr ⟨C, hC, h1, (s, i), hp, rfl, hx⟩

private theorem posD_le_singCol {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i : Fin m} (hS : isSinglePos cs s i = true) :
    posD R s i ≤ (singCol R cs s).length :=
  nodup_len_le_of_subset (posPal_nodup R s i) (fun _ hx => pal_sub_singCol hsub hclo hpw hS hx)

private theorem sing_absent_other {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    {s : Bool} {x : Z5} (hx : x ∈ singCol R cs s) (j : Fin m) :
    x ∉ posPal R (!s) j := by
  intro hj
  obtain ⟨C, hC, h1, ⟨s', i⟩, hp, rfl, hxp⟩ := (mem_singCol_iff R cs s x).mp hx
  have hiC := pos_all_in_comp hsub hclo hC hp hxp
  have hjC : (!s', j, x) ∈ C :=
    hclo C hC _ hiC _ ((mem_posPal_iff R (!s') j x).mp hj) (Or.inr (Or.inl ⟨by cases s' <;> simp, rfl⟩))
  have hqp : (!s', j) ∈ posSet C := (mem_posSet_iff C (!s', j)).mpr ⟨x, hjC⟩
  have hne : (s', i) ≠ (!s', j) := fun e => by
    have := congrArg Prod.fst e; cases s' <;> simp at this
  have hle := nodup_len_le_of_subset (ys := posSet C) (by simp [hne] : ([(s', i), (!s', j)]).Nodup)
    (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
  simp at hle; omega

private theorem posD_le_compl_sing {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (s : Bool) (i : Fin m) :
    posD R s i ≤ 5 - (singCol R cs (!s)).length := by
  have hnd : (posPal R s i ++ singCol R cs (!s)).Nodup :=
    List.nodup_append.mpr ⟨posPal_nodup R s i, singCol_nodup R cs (!s), fun x hx y hy heq => by
      subst heq; exact sing_absent_other hsub hclo (by simpa using hy) i (by simpa using hx)⟩
  have hle := nodup_len_le_of_subset hnd (fun x _ => List.mem_finRange x)
  rw [List.length_append, List.length_finRange] at hle
  change (posPal R s i).length ≤ _; omega

private theorem sing_len_sum_le_5 {m : Nat} {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C) :
    (singCol R cs false).length + (singCol R cs true).length ≤ 5 := by
  have hnd : (singCol R cs false ++ singCol R cs true).Nodup :=
    List.nodup_append.mpr ⟨singCol_nodup R cs false, singCol_nodup R cs true, fun x hx y hy heq => by
      subst heq
      obtain ⟨C, hC, _, ⟨s', j⟩, hp, hs', hxp⟩ := (mem_singCol_iff R cs true x).mp hy
      cases hs'
      exact sing_absent_other hsub hclo hx j hxp⟩
  have hle := nodup_len_le_of_subset hnd (fun x _ => List.mem_finRange x)
  rw [List.length_append, List.length_finRange] at hle; exact hle

private theorem nbr_disj {m : Nat} (_hm : 3 ≤ m) {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    {C : List (Vtx m)} (hC : C ∈ cs) {s : Bool} {i j : Fin m}
    (hi : (s, i) ∈ posSet C) (hj_out : (s, j) ∉ posSet C)
    (hadj_pos : fwdDist m i j = 1 ∨ fwdDist m j i = 1)
    {x : Z5} (hx : x ∈ posPal R s i) : x ∉ posPal R s j := by
  intro hy
  have hiC := pos_all_in_comp hsub hclo hC hi hx
  have hjC : (s, j, x) ∈ C :=
    hclo C hC _ hiC _ ((mem_posPal_iff R s j x).mp hy) (Or.inr (Or.inr (Or.inl ⟨rfl, hadj_pos, rfl⟩)))
  exact hj_out ((mem_posSet_iff C (s, j)).mpr ⟨x, hjC⟩)

private theorem nbr_out_of_single {m : Nat} (hm : 3 ≤ m) {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i j : Fin m} (hS : isSinglePos cs s i = true) (hne : i ≠ j)
    (hadj_pos : fwdDist m i j = 1 ∨ fwdDist m j i = 1)
    {x : Z5} (hx : x ∈ posPal R s i) : x ∉ posPal R s j := by
  obtain ⟨C, hC, h1, hp⟩ := (isSinglePos_iff hsub hclo hpw s i).mp hS
  have hout : (s, j) ∉ posSet C := fun hj => by
    have hle := nodup_len_le_of_subset (ys := posSet C)
      (by simp [show (s, i) ≠ (s, j) from fun e => hne (congrArg Prod.snd e)] : ([(s, i), (s, j)]).Nodup)
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
    simp at hle; omega
  exact nbr_disj hm hsub hclo hC hp hout hadj_pos hx

private theorem posD_le2_of_unmarked {m : Nat} {R : List (Vtx m)}
    {C : List (Vtx m)} (hunm : isMarked R C = false) {p : Bool × Fin m} (hp : p ∈ posSet C) :
    posD R p.1 p.2 ≤ 2 := by
  apply Classical.byContradiction; intro hgt
  obtain ⟨x, hx, hx2⟩ := z5_constrained_of_three (posPal_nodup R p.1 p.2) (by unfold posD at hgt; omega)
  have hmk : isMarked R C = true :=
    List.any_eq_true.mpr ⟨p, hp, decide_eq_true ⟨x, hx, hx2⟩⟩
  rw [hunm] at hmk; cases hmk

private theorem double_same_constr_unique {m : Nat} (hodd : m % 2 = 1)
    {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i j : Fin m} {x : Z5}
    (hSi : isSinglePos cs s i = true) (hSj : isSinglePos cs s j = true)
    (hi : x ∈ posPal R s i ∧ x + 2 ∈ posPal R s i)
    (hj : x ∈ posPal R s j ∧ x + 2 ∈ posPal R s j) : i = j := by
  apply Classical.byContradiction; intro hne
  obtain ⟨Ci, hCi, h1i, hpi⟩ := (isSinglePos_iff hsub hclo hpw s i).mp hSi
  obtain ⟨Cj, hCj, _, hpj⟩ := (isSinglePos_iff hsub hclo hpw s j).mp hSj
  have hmeet : Ci = Cj := by
    cases hs : s
    · rw [hs] at hpi hpj hi hj
      by_cases hpar : fwdDist m i j % 2 = 1
      · have h1 := pos_all_in_comp hsub hclo hCi hpi hi.1
        have h2 := hclo Ci hCi _ h1 _ ((mem_posPal_iff R false j (x + 2)).mp hj.2)
          (Or.inr (Or.inr (Or.inr ⟨rfl, hne, Or.inl ⟨hpar, rfl⟩⟩)))
        exact pairwise_eq_of_mem hpw hCi hCj h2 (pos_all_in_comp hsub hclo hCj hpj hj.2)
      · have hpar' : fwdDist m j i % 2 = 1 := by have := fwdDist_add_symm hne; omega
        have h1 := pos_all_in_comp hsub hclo hCj hpj hj.1
        have h2 := hclo Cj hCj _ h1 _ ((mem_posPal_iff R false i (x + 2)).mp hi.2)
          (Or.inr (Or.inr (Or.inr ⟨rfl, Ne.symm hne, Or.inl ⟨hpar', rfl⟩⟩)))
        exact (pairwise_eq_of_mem hpw hCj hCi h2 (pos_all_in_comp hsub hclo hCi hpi hi.2)).symm
    · rw [hs] at hpi hpj hi hj
      by_cases hpar : fwdDist m i j % 2 = 1
      · have h1 := pos_all_in_comp hsub hclo hCi hpi hi.2
        have h2 := hclo Ci hCi _ h1 _ ((mem_posPal_iff R true j x).mp hj.1)
          (Or.inr (Or.inr (Or.inr ⟨rfl, hne, Or.inl ⟨hpar, by simp [shift3, z5_add2_sub2]⟩⟩)))
        exact pairwise_eq_of_mem hpw hCi hCj h2 (pos_all_in_comp hsub hclo hCj hpj hj.1)
      · have hpar' : fwdDist m j i % 2 = 1 := by have := fwdDist_add_symm hne; omega
        have h1 := pos_all_in_comp hsub hclo hCj hpj hj.2
        have h2 := hclo Cj hCj _ h1 _ ((mem_posPal_iff R true i x).mp hi.1)
          (Or.inr (Or.inr (Or.inr ⟨rfl, Ne.symm hne, Or.inl ⟨hpar', by simp [shift3, z5_add2_sub2]⟩⟩)))
        exact (pairwise_eq_of_mem hpw hCj hCi h2 (pos_all_in_comp hsub hclo hCi hpi hi.1)).symm
  subst hmeet
  have hle := nodup_len_le_of_subset (ys := posSet Ci)
    (by simp [show (s, i) ≠ (s, j) from fun e => hne (congrArg Prod.snd e)] : ([(s, i), (s, j)]).Nodup)
    (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
  simp at hle; omega

private theorem pal_eq_two_pair {m : Nat} {R : List (Vtx m)} {s : Bool} {i : Fin m}
    (hd2 : posD R s i = 2) :
    ∃ x y : Z5, x ≠ y ∧ ∀ z : Z5, z ∈ posPal R s i ↔ z = x ∨ z = y := by
  cases h : posPal R s i with
  | nil => simp [posD, h] at hd2
  | cons x r1 =>
    cases r1 with
    | nil => simp [posD, h] at hd2
    | cons y r2 =>
      cases r2 with
      | nil =>
        have hnd := posPal_nodup R s i; rw [h] at hnd
        have hxy : x ≠ y := by simp at hnd; exact hnd
        exact ⟨x, y, hxy, fun z => by simp⟩
      | cons _ _ => simp [posD, h] at hd2

private theorem double_single_unconstr_nbrs {m : Nat} (hm : 3 ≤ m) {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {s : Bool} {i : Fin m} (hS : isSinglePos cs s i = true)
    (hd2 : posD R s i = 2)
    (hunc : ¬ ∃ x : Z5, x ∈ posPal R s i ∧ x + 2 ∈ posPal R s i) :
    ∃ x : Z5, (x ∈ posPal R s i ∧ x + 1 ∈ posPal R s i) ∧
      (∀ y ∈ posPal R s (prevPos (by omega) i), y = if s = false then x + 2 else x + 4) ∧
      (∀ y ∈ posPal R s (nextPos (by omega) i), y = if s = false then x + 4 else x + 2) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨u, v, huv, hiff⟩ := pal_eq_two_pair hd2
  have hu : u ∈ posPal R s i := (hiff u).mpr (.inl rfl)
  have hv : v ∈ posPal R s i := (hiff v).mpr (.inr rfl)
  have h1 : v ≠ u + 2 := fun e => hunc ⟨u, hu, e ▸ hv⟩
  have h2 : u ≠ v + 2 := fun e => hunc ⟨v, hv, e ▸ hu⟩
  obtain ⟨x, hx0, hx1⟩ : ∃ x : Z5, x ∈ posPal R s i ∧ x + 1 ∈ posPal R s i := by
    rcases z5_pair_unconstr u v huv h1 h2 with rfl | rfl
    · exact ⟨u, hu, hv⟩
    · exact ⟨v, hv, hu⟩
  obtain ⟨C, hC, hlen1, hp⟩ := (isSinglePos_iff hsub hclo hpw s i).mp hS
  have hout : ∀ j : Fin m, i ≠ j → (s, j) ∉ posSet C := fun j hne hj => by
    have hle := nodup_len_le_of_subset (ys := posSet C)
      (by simp [show (s, i) ≠ (s, j) from fun e => hne (congrArg Prod.snd e)] : ([(s, i), (s, j)]).Nodup)
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
    simp at hle; omega
  have hforb3_prev : ∀ y ∈ posPal R s (prevPos hm2 i), ∀ z ∈ posPal R s i, z ≠ shift3 s y := by
    intro y hy z hz heq
    have hzC := pos_all_in_comp hsub hclo hC hp hz
    have hyC := hclo C hC _ hzC _ ((mem_posPal_iff R s (prevPos hm2 i) y).mp hy)
      (Or.inr (Or.inr (Or.inr ⟨rfl, (prev_ne_self hm i).symm,
        Or.inr ⟨by simp [(fwdDist_prev_next hm2 i).1], heq⟩⟩)))
    exact hout (prevPos hm2 i) (prev_ne_self hm i).symm ((mem_posSet_iff C _).mpr ⟨y, hyC⟩)
  have hforb3_next : ∀ y ∈ posPal R s (nextPos hm2 i), ∀ z ∈ posPal R s i, y ≠ shift3 s z := by
    intro y hy z hz heq
    have hzC := pos_all_in_comp hsub hclo hC hp hz
    have hyC := hclo C hC _ hzC _ ((mem_posPal_iff R s (nextPos hm2 i) y).mp hy)
      (Or.inr (Or.inr (Or.inr ⟨rfl, (next_ne_self hm i).symm,
        Or.inl ⟨by simp [(fwdDist_prev_next hm2 i).2], heq⟩⟩)))
    exact hout (nextPos hm2 i) (next_ne_self hm i).symm ((mem_posSet_iff C _).mpr ⟨y, hyC⟩)
  refine ⟨x, ⟨hx0, hx1⟩, ?_, ?_⟩
  · intro y hy
    have hne0 : y ≠ x := fun e => nbr_out_of_single hm hsub hclo hpw hS (prev_ne_self hm i).symm (.inr (fwdDist_prev_next hm2 i).1) hx0 (e ▸ hy)
    have hne1 : y ≠ x + 1 := fun e => nbr_out_of_single hm hsub hclo hpw hS (prev_ne_self hm i).symm (.inr (fwdDist_prev_next hm2 i).1) hx1 (e ▸ hy)
    cases hs : s
    · rw [hs] at hy hx0 hx1 hforb3_prev
      exact z5_double_A_left x y hne0 hne1 (fun e => hforb3_prev y hy x hx0 e.symm) (fun e => hforb3_prev y hy (x + 1) hx1 e.symm)
    · rw [hs] at hy hx0 hx1 hforb3_prev
      exact z5_double_B_left x y hne0 hne1 (hforb3_prev y hy x hx0) (hforb3_prev y hy (x + 1) hx1)
  · intro y hy
    have hne0 : y ≠ x := fun e => nbr_out_of_single hm hsub hclo hpw hS (next_ne_self hm i).symm (.inl (fwdDist_prev_next hm2 i).2) hx0 (e ▸ hy)
    have hne1 : y ≠ x + 1 := fun e => nbr_out_of_single hm hsub hclo hpw hS (next_ne_self hm i).symm (.inl (fwdDist_prev_next hm2 i).2) hx1 (e ▸ hy)
    cases hs : s
    · rw [hs] at hy hx0 hx1 hforb3_next
      exact z5_double_A_right x y hne0 hne1 (hforb3_next y hy x hx0) (hforb3_next y hy (x + 1) hx1)
    · rw [hs] at hy hx0 hx1 hforb3_next
      exact z5_double_B_right x y hne0 hne1 (hforb3_next y hy x hx0) (hforb3_next y hy (x + 1) hx1)

private theorem posD_le1_of_single_color {m : Nat} {R : List (Vtx m)} {s : Bool} {i : Fin m} {c0 : Z5}
    (h : ∀ y ∈ posPal R s i, y = c0) : posD R s i ≤ 1 := by
  have := nodup_len_le_of_subset (ys := [c0]) (posPal_nodup R s i) (fun y hy => by simp [h y hy])
  simpa [posD] using this

private theorem allPos_sum_split {m : Nat} (f : Bool × Fin m → Int) :
    ((allPos m).map f).sum =
      ((List.finRange m).map (fun i => f (false, i))).sum +
      ((List.finRange m).map (fun i => f (true, i))).sum := by
  simp [allPos, List.map_append, List.sum_append, List.map_map, Function.comp_def]

private theorem sum_posVal_le_D6 {m : Nat} {S R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hRn : R.Nodup) (hSlen : S.length + R.length = 10 * m)
    (hne : ∀ C ∈ cs, C ≠ [])
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂)) :
    ((allPos m).map (posVal R cs)).sum ≤ 6 * (S.length : Int) - 24 * (cs.length : Int) := by
  have hlen : ∀ (ps : List (Bool × Fin m)),
      (ps.map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum =
      30 * (ps.length : Int) - 6 * ((ps.map (fun p => posD R p.1 p.2)).sum : Int) := by
    intro ps; induction ps with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.natCast_one]
      omega
  have hbase : ((allPos m).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum = 6 * (S.length : Int) := by
    rw [hlen (allPos m), allPos_length m, sum_posD_eq_len hRn]; omega
  let chg : Bool × Fin m → Int := fun p => if posD R p.1 p.2 = 0 then 0 else charge6 (compSize cs p)
  have hpv : ((allPos m).map (posVal R cs)).sum =
      ((allPos m).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum - ((allPos m).map chg).sum := by
    have heq : (allPos m).map (posVal R cs) = (allPos m).map (fun p => ((30 : Int) - 6 * (posD R p.1 p.2 : Int)) - chg p) := by
      apply List.map_congr_left; intro p _; unfold posVal chg
      by_cases h0 : posD R p.1 p.2 = 0 <;> simp [h0]
    rw [heq, int_sum_map_sub]
  have hchg_occ : ((allPos m).map chg).sum =
      (((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map (fun p => charge6 (compSize cs p))).sum := by
    rw [int_sum_filter_split (allPos m) (fun p => decide (0 < posD R p.1 p.2)) chg]
    have hzero : (((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map chg).sum = 0 := by
      have : ((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map chg =
          ((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hle := (List.mem_filter.mp hp).2
        have h0 : posD R p.1 p.2 = 0 := by
          cases hd : decide (0 < posD R p.1 p.2)
          · have := of_decide_eq_false hd; omega
          · rw [hd] at hle; cases hle
        simp [chg, h0]
      rw [this, int_sum_map_const]; simp
    have hpos_eq : ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map chg =
        ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map (fun p => charge6 (compSize cs p)) := by
      apply List.map_congr_left; intro p hp
      have hpos : 0 < posD R p.1 p.2 := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      simp [chg, show posD R p.1 p.2 ≠ 0 by omega]
    rw [hzero, hpos_eq]; omega
  have hcs_ge : 24 * (cs.length : Int) ≤
      (cs.map (fun C => ((posSet C).map (fun p => charge6 (compSize cs p))).sum)).sum := by
    have haux : ∀ ds : List (List (Vtx m)), (∀ C ∈ ds, C ∈ cs) → (∀ C ∈ ds, 1 ≤ (posSet C).length) →
        24 * (ds.length : Int) ≤ (ds.map (fun C => ((posSet C).map (fun p => charge6 (compSize cs p))).sum)).sum := by
      intro ds; induction ds with
      | nil => intro _ _; simp
      | cons C rest ih =>
        intro hmem hpos
        have hC : C ∈ cs := hmem C (by simp)
        have h1 : 1 ≤ (posSet C).length := hpos C (by simp)
        have hmap : (posSet C).map (fun p => charge6 (compSize cs p)) =
            (posSet C).map (fun _ => charge6 (posSet C).length) := by
          apply List.map_congr_left; intro p hp; rw [compSize_eq hsub hclo hpw hC hp]
        rw [List.map_cons, List.sum_cons, hmap, int_sum_map_const]
        have hge := charge6_mul_ge_24 h1
        have hih := ih (fun D hD => hmem D (by simp [hD])) (fun D hD => hpos D (by simp [hD]))
        simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; omega
    exact haux cs (fun _ h => h) (fun C hC => by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hne C hC)
      exact List.length_pos_of_mem ((mem_posSet_iff C (v.1, v.2.1)).mpr ⟨v.2.2, hv⟩))
  have hsum_eq := sum_posSets_eq_sum_occ hsub hclo hcov hpw (fun p => charge6 (compSize cs p))
  rw [hpv, hbase, hchg_occ, ← hsum_eq]; omega

private theorem sum_hybVal_le_D6 {m : Nat} {S R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hRn : R.Nodup) (hSlen : S.length + R.length = 10 * m)
    (hne : ∀ C ∈ cs, C ≠ [])
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂)) :
    ((allPos m).map (hybVal R cs)).sum - 24 * ((cs.filter (fun C => isMarked R C)).length : Int) ≤
      6 * (S.length : Int) - 24 * (cs.length : Int) := by
  have hlen : ∀ (ps : List (Bool × Fin m)),
      (ps.map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum =
      30 * (ps.length : Int) - 6 * ((ps.map (fun p => posD R p.1 p.2)).sum : Int) := by
    intro ps; induction ps with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.natCast_one]; omega
  have hbase : ((allPos m).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum = 6 * (S.length : Int) := by
    rw [hlen (allPos m), allPos_length m, sum_posD_eq_len hRn]; omega
  let chg : Bool × Fin m → Int := fun p =>
    if posD R p.1 p.2 = 0 || isMkPos R cs p then 0 else charge6 (compSize cs p)
  have hhv : ((allPos m).map (hybVal R cs)).sum =
      ((allPos m).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum - ((allPos m).map chg).sum := by
    have heq : (allPos m).map (hybVal R cs) =
        (allPos m).map (fun p => ((30 : Int) - 6 * (posD R p.1 p.2 : Int)) - chg p) := by
      apply List.map_congr_left; intro p _; unfold hybVal chg
      by_cases h0 : posD R p.1 p.2 = 0
      · simp [h0]
      · cases hmk : isMkPos R cs p <;> simp [h0]
    rw [heq, int_sum_map_sub]
  let chgOcc : Bool × Fin m → Int := fun p => if isMkPos R cs p then 0 else charge6 (compSize cs p)
  have hchg_occ : ((allPos m).map chg).sum =
      (((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map chgOcc).sum := by
    rw [int_sum_filter_split (allPos m) (fun p => decide (0 < posD R p.1 p.2)) chg]
    have hzero : (((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map chg).sum = 0 := by
      have : ((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map chg =
          ((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left; intro p hp
        have hle := (List.mem_filter.mp hp).2
        have h0 : posD R p.1 p.2 = 0 := by
          cases hd : decide (0 < posD R p.1 p.2)
          · have := of_decide_eq_false hd; omega
          · rw [hd] at hle; cases hle
        simp [chg, h0]
      rw [this, int_sum_map_const]; simp
    have hpos_eq : ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map chg =
        ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map chgOcc := by
      apply List.map_congr_left; intro p hp
      have hpos : 0 < posD R p.1 p.2 := decide_eq_true_eq.mp (List.mem_filter.mp hp).2
      simp [chg, chgOcc, show posD R p.1 p.2 ≠ 0 by omega]
    rw [hzero, hpos_eq]; omega
  have hcs_ge : 24 * (cs.length : Int) - 24 * ((cs.filter (fun C => isMarked R C)).length : Int) ≤
      (cs.map (fun C => ((posSet C).map chgOcc).sum)).sum := by
    have haux : ∀ ds : List (List (Vtx m)), (∀ C ∈ ds, C ∈ cs) →
        24 * (ds.length : Int) - 24 * ((ds.filter (fun C => isMarked R C)).length : Int) ≤
        (ds.map (fun C => ((posSet C).map chgOcc).sum)).sum := by
      intro ds; induction ds with
      | nil => intro _; simp
      | cons C rest ih =>
        intro hmem; have hC := hmem C (by simp)
        have hih := ih (fun D hD => hmem D (by simp [hD]))
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hne C hC)
        have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem ((mem_posSet_iff C (v.1, v.2.1)).mpr ⟨v.2.2, hv⟩)
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons, Int.natCast_add, Int.natCast_one]
        cases hmk : isMarked R C
        · have hmap : (posSet C).map chgOcc = (posSet C).map (fun _ => charge6 (posSet C).length) := by
            apply List.map_congr_left; intro p hp
            unfold chgOcc; rw [isMkPos_iff hsub hclo hpw hC hp, hmk, compSize_eq hsub hclo hpw hC hp]; simp
          rw [hmap, int_sum_map_const]
          have hge := charge6_mul_ge_24 h1
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have hmap : (posSet C).map chgOcc = (posSet C).map (fun _ => (0 : Int)) := by
            apply List.map_congr_left; intro p hp
            unfold chgOcc; rw [isMkPos_iff hsub hclo hpw hC hp, hmk]; simp
          rw [hmap, int_sum_map_const]
          simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one]; omega
    exact haux cs (fun _ h => h)
  have hsum_eq := sum_posSets_eq_sum_occ hsub hclo hcov hpw chgOcc
  rw [hhv, hbase, hchg_occ, ← hsum_eq]; omega

/-! ## Case 1a: `a = b = 0` -/

private theorem cut_case_00 {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1)
    {S R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hRn : R.Nodup) (hS_ge_m : m ≤ S.length) (hSlen : S.length + R.length = 10 * m)
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {c : Nat} (hc_le : c ≤ cs.length) (hc_eq_c : cs = allComps (HadjBool m) R)
    (hnoS : ∀ C ∈ cs, 2 ≤ (posSet C).length) :
    4 * c + 3 ≤ S.length := by
  have hcomp_lb : ∀ C ∈ cs,
      (if isMarked R C then (-24 : Int) else 12) ≤
      ((posSet C).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum - 24 := by
    intro C hC
    have hs2 : 2 ≤ (posSet C).length := hnoS C hC
    cases hmk : isMarked R C
    · have hle := int_sum_map_le (posSet C) (fun _ => (18 : Int))
        (fun p => 30 - 6 * (posD R p.1 p.2 : Int))
        (fun p hp => by have := posD_le2_of_unmarked hmk hp; omega)
      rw [int_sum_map_const] at hle
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hle := int_sum_map_le (posSet C) (fun _ => (0 : Int))
        (fun p => 30 - 6 * (posD R p.1 p.2 : Int))
        (fun p _ => by have := posD_le_5 R p.1 p.2; omega)
      rw [int_sum_map_const] at hle
      simp only [↓reduceIte]; omega
  let unm := cs.filter (fun C => !isMarked R C)
  let mk := cs.filter (fun C => isMarked R C)
  have hmk_le : mk.length ≤ 10 := by
    change ((cs.filter (fun C => isMarked R C)).length ≤ 10)
    rw [hc_eq_c]; exact marked_count_le_10 hodd hRn
  have hpart : unm.length + mk.length = cs.length := by
    have h1 := filter_len_add (xs := cs) (fun C => isMarked R C)
    change mk.length + unm.length = cs.length at h1; omega
  have hsum_cs : ∀ ds : List (List (Vtx m)), (∀ C ∈ ds, C ∈ cs) →
      12 * ((ds.filter (fun C => !isMarked R C)).length : Int) -
      24 * ((ds.filter (fun C => isMarked R C)).length : Int) ≤
      (ds.map (fun C => ((posSet C).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum)).sum -
      24 * (ds.length : Int) := by
    intro ds; induction ds with
    | nil => intro _; simp
    | cons C rest ih =>
      intro hmem
      have h1 := hcomp_lb C (hmem C (by simp))
      have hih := ih (fun D hD => hmem D (by simp [hD]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, Int.natCast_add, Int.natCast_one]
      cases hmk : isMarked R C
      · simp only [hmk, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one] at h1 ⊢
        omega
      · simp only [hmk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one] at h1 ⊢
        omega
  have hlb := hsum_cs cs (fun _ h => h)
  change 12 * (unm.length : Int) - 24 * (mk.length : Int) ≤ _ at hlb
  have hsum_occ := sum_posSets_eq_sum_occ hsub hclo hcov hpw (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))
  have hlen : ∀ (ps : List (Bool × Fin m)),
      (ps.map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum =
      30 * (ps.length : Int) - 6 * ((ps.map (fun p => posD R p.1 p.2)).sum : Int) := by
    intro ps; induction ps with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.natCast_add, Int.natCast_one]; omega
  have hfull : ((allPos m).map (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum = 6 * (S.length : Int) := by
    rw [hlen (allPos m), allPos_length m, sum_posD_eq_len hRn]; omega
  have hsplit := int_sum_filter_split (allPos m) (fun p => decide (0 < posD R p.1 p.2))
    (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))
  have hnonneg_emp : 0 ≤ (((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2))).map
      (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))).sum := by
    have hle := int_sum_map_le ((allPos m).filter (fun p => !decide (0 < posD R p.1 p.2)))
      (fun _ => (0 : Int)) (fun p => (30 : Int) - 6 * (posD R p.1 p.2 : Int))
      (fun p _ => by have := posD_le_5 R p.1 p.2; omega)
    rw [int_sum_map_const] at hle; simpa using hle
  have hD6 : 12 * (unm.length : Int) - 24 * (mk.length : Int) ≤ 6 * (S.length : Int) - 24 * (c : Int) := by
    have hcs_c : (c : Int) ≤ (cs.length : Int) := by exact_mod_cast hc_le
    omega
  by_cases hunm21 : unm.length ≤ 21
  · omega
  · omega

/-! ## Case 1b: `b <= 1, a >= 1` -/

private theorem cut_case_1b {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1)
    {S R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hRn : R.Nodup) (hSlen : S.length + R.length = 10 * m)
    (hne : ∀ C ∈ cs, C ≠ [])
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {c : Nat} (hc_le : c ≤ cs.length) (hc_eq_c : cs = allComps (HadjBool m) R)
    (ha1 : 1 ≤ (singCol R cs false).length) (hb1 : (singCol R cs true).length ≤ 1) :
    4 * c + 3 ≤ S.length := by
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hhyb := sum_hybVal_le_D6 hRn hSlen hne hsub hclo hcov hpw
  have hmk_le : (cs.filter (fun C => isMarked R C)).length ≤ 10 := by
    rw [hc_eq_c]; exact marked_count_le_10 hodd hRn
  -- Side B: singles give 0, non-singles give >= 6, flanked non-singles give >= 12
  let isSB : Fin m → Bool := fun i => isSinglePos cs true i
  have hSB_nc : ∀ i : Fin m, isSB i = true → isSB (nextPos hm2 i) = false := by
    intro i hi
    cases hni : isSB (nextPos hm2 i)
    · rfl
    · have hpi := (isSinglePos_compSize hsub hclo hpw hi).2
      have hpn := (isSinglePos_compSize hsub hclo hpw hni).2
      cases hp : posPal R true i with
      | nil => simp [posD, hp] at hpi
      | cons x _ =>
        cases hq : posPal R true (nextPos hm2 i) with
        | nil => simp [posD, hq] at hpn
        | cons y _ =>
          have hx : x ∈ singCol R cs true := pal_sub_singCol hsub hclo hpw hi (by rw [hp]; simp)
          have hy : y ∈ singCol R cs true := pal_sub_singCol hsub hclo hpw hni (by rw [hq]; simp)
          have hxy : x = y := by
            cases hsb : singCol R cs true with
            | nil => rw [hsb] at hx; simp at hx
            | cons c0 r =>
              cases r with
              | nil => rw [hsb] at hx hy; simp at hx hy; rw [hx, hy]
              | cons _ _ => rw [hsb] at hb1; simp at hb1
          exact False.elim (nbr_out_of_single hm3 hsub hclo hpw hi (next_ne_self hm3 i).symm
            (.inl (fwdDist_prev_next hm2 i).2) (x := x) (by rw [hp]; simp) (by rw [hxy, hq]; simp))
  have hB_pt : ∀ i : Fin m,
      (if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6) ≤
      hybVal R cs (true, i) := by
    intro i; unfold hybVal
    cases hsi : isSB i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : posD R true i = 0
      · simp only [h0, ↓reduceIte]; split <;> omega
      · simp only [h0, ↓reduceIte]
        have hpos : 0 < posD R true i := by omega
        obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (true, i) hpos
        have hs_ge2 : 2 ≤ (posSet C).length := by
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hne C hC)
          have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem ((mem_posSet_iff C (v.1, v.2.1)).mpr ⟨v.2.2, hv⟩)
          by_cases heq1 : (posSet C).length = 1
          · have hst : isSB i = true := (isSinglePos_iff hsub hclo hpw true i).mpr ⟨C, hC, heq1, hpC⟩
            rw [hsi] at hst; cases hst
          · omega
        have hcs_ge2 : 2 ≤ compSize cs (true, i) := by rwa [compSize_eq hsub hclo hpw hC hpC]
        have hch_le : charge6 (compSize cs (true, i)) ≤ 12 := charge6_le_12 hcs_ge2
        rw [isMkPos_iff hsub hclo hpw hC hpC]
        cases hfl : isSB (prevPos hm2 i) && isSB (nextPos hm2 i)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hmk : isMarked R C
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have := posD_le2_of_unmarked hmk hpC; dsimp only at this ⊢; omega
          · simp only [↓reduceIte]
            have := posD_le_compl_sing hsub hclo true i; simp only [Bool.not_true] at this; omega
        · simp only [↓reduceIte]
          have hsp_sn := (Bool.and_eq_true _ _).mp hfl
          have hsp := hsp_sn.1
          have hsn := hsp_sn.2
          have hpp := (isSinglePos_compSize hsub hclo hpw hsp).2
          have hpx : ∃ x : Z5, x ∈ posPal R true (prevPos hm2 i) ∧ ∀ y ∈ posPal R true (nextPos hm2 i), y = x := by
            cases h1 : posPal R true (prevPos hm2 i) with
            | nil => simp [posD, h1] at hpp
            | cons x _ =>
              have hxm : x ∈ posPal R true (prevPos hm2 i) := by rw [h1]; simp
              refine ⟨x, by simp, fun y hy => ?_⟩
              have hx := pal_sub_singCol hsub hclo hpw hsp hxm
              have hy' := pal_sub_singCol hsub hclo hpw hsn hy
              cases hsb : singCol R cs true with
              | nil => rw [hsb] at hx; simp at hx
              | cons c0 r =>
                cases r with
                | nil => rw [hsb] at hx hy'; simp at hx hy'; rw [hx, hy']
                | cons _ _ => rw [hsb] at hb1; simp at hb1
          obtain ⟨x, hxP, hnext_eq⟩ := hpx
          have hpn := (isSinglePos_compSize hsub hclo hpw hsn).2
          have hxN : x ∈ posPal R true (nextPos hm2 i) := by
            cases h2 : posPal R true (nextPos hm2 i) with
            | nil => simp [posD, h2] at hpn
            | cons y _ => have := hnext_eq y (by rw [h2]; simp); subst this; simp
          have hforb : ∀ z ∈ posPal R true i, z = x - 1 ∨ z = x + 1 := by
            intro z hz
            have hne_x : z ≠ x := fun e => nbr_out_of_single hm3 hsub hclo hpw hsp (prev_ne_self hm3 i)
              (.inl (fwdDist_prev_next hm2 i).1) hxP (e ▸ hz)
            obtain ⟨Cp, hCp, h1p, hpp'⟩ := (isSinglePos_iff hsub hclo hpw true (prevPos hm2 i)).mp hsp
            obtain ⟨Cn, hCn, h1n, hpn'⟩ := (isSinglePos_iff hsub hclo hpw true (nextPos hm2 i)).mp hsn
            have hne_m2 : z ≠ x - 2 := fun e => by
              have hC1 := pos_all_in_comp hsub hclo hCp hpp' hxP
              have hC2 := hclo Cp hCp _ hC1 _ ((mem_posPal_iff R true i z).mp hz)
                (Or.inr (Or.inr (Or.inr ⟨rfl, prev_ne_self hm3 i, Or.inl ⟨by simp [(fwdDist_prev_next hm2 i).1], e⟩⟩)))
              have hle := nodup_len_le_of_subset (ys := posSet Cp)
                (by simp [show (true, prevPos hm2 i) ≠ (true, i) from fun q => prev_ne_self hm3 i (congrArg Prod.snd q)] : ([(true, prevPos hm2 i), (true, i)]).Nodup)
                (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpp'; exact (mem_posSet_iff Cp _).mpr ⟨z, hC2⟩)
              simp at hle; omega
            have hne_p2 : z ≠ x + 2 := fun e => by
              have hC1 := pos_all_in_comp hsub hclo hCn hpn' hxN
              have hC2 := hclo Cn hCn _ hC1 _ ((mem_posPal_iff R true i z).mp hz)
                (Or.inr (Or.inr (Or.inr ⟨rfl, next_ne_self hm3 i, Or.inr ⟨by simp [(fwdDist_prev_next hm2 i).2],
                  by rw [e]; exact (by decide : ∀ t : Z5, t = t + 2 - 2) x⟩⟩)))
              have hle := nodup_len_le_of_subset (ys := posSet Cn)
                (by simp [show (true, nextPos hm2 i) ≠ (true, i) from fun q => next_ne_self hm3 i (congrArg Prod.snd q)] : ([(true, nextPos hm2 i), (true, i)]).Nodup)
                (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpn'; exact (mem_posSet_iff Cn _).mpr ⟨z, hC2⟩)
              simp at hle; omega
            exact (by decide : ∀ a b : Z5, b ≠ a → b ≠ a - 2 → b ≠ a + 2 → b = a - 1 ∨ b = a + 1) x z hne_x hne_m2 hne_p2
          have hd_le2 : posD R true i ≤ 2 := by
            have := nodup_len_le_of_subset (ys := [x - 1, x + 1]) (posPal_nodup R true i)
              (fun z hz => by simp [hforb z hz])
            simpa [posD] using this
          cases hmk : isMarked R C
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hd_le1 : posD R true i ≤ 1 := Classical.byContradiction (fun hgt => by
              have hm1 : x - 1 ∈ posPal R true i := Classical.byContradiction (fun hn => by
                have := nodup_len_le_of_subset (ys := [x + 1]) (posPal_nodup R true i)
                  (fun z hz => by simp; rcases hforb z hz with rfl | rfl; exact False.elim (hn hz); rfl)
                simp at this; unfold posD at hgt; omega)
              have hm2' : x + 1 ∈ posPal R true i := Classical.byContradiction (fun hn => by
                have := nodup_len_le_of_subset (ys := [x - 1]) (posPal_nodup R true i)
                  (fun z hz => by simp; rcases hforb z hz with rfl | rfl; rfl; exact False.elim (hn hz))
                simp at this; unfold posD at hgt; omega)
              have hmkT : isMarked R C = true := List.any_eq_true.mpr ⟨(true, i), hpC,
                decide_eq_true ⟨x - 1, hm1, by rw [(by decide : ∀ t : Z5, t - 1 + 2 = t + 1) x]; exact hm2'⟩⟩
              rw [hmk] at hmkT; cases hmkT)
            omega
          · simp only [↓reduceIte]; omega
    · simp only [↓reduceIte]
      have ⟨hcs1, hpos⟩ := isSinglePos_compSize hsub hclo hpw hsi
      have hd1 : posD R true i ≤ 1 := Nat.le_trans (posD_le_singCol hsub hclo hpw hsi) hb1
      have hmkF : isMkPos R cs (true, i) = false := by
        obtain ⟨C, hC, hlen1, hpC⟩ := (isSinglePos_iff hsub hclo hpw true i).mp hsi
        rw [isMkPos_iff hsub hclo hpw hC hpC]
        cases hmk : isMarked R C
        · rfl
        · rcases List.any_eq_true.mp hmk with ⟨q, hq, hcon⟩
          have hqp : q = (true, i) := by
            apply Classical.byContradiction; intro hne'
            have hle := nodup_len_le_of_subset (ys := posSet C) (by simp [hne'] : ([q, (true, i)]).Nodup)
              (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
            simp at hle; omega
          subst hqp
          obtain ⟨x, hx, hx2⟩ := decide_eq_true_eq.mp hcon
          have hle := nodup_len_le_of_subset (ys := posPal R true i) (by simp [z5_ne_add2 x] : ([x, x + 2]).Nodup)
            (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
          simp at hle; unfold posD at hd1; omega
      simp only [show posD R true i ≠ 0 by omega, ↓reduceIte, hmkF, Bool.false_eq_true, hcs1, charge6]
      omega
  let u := ((List.finRange m).filter isSB).length
  let f := ((List.finRange m).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))).length
  have hB_sum : 6 * ((m : Int) - (u : Int) + (f : Int)) ≤ ((List.finRange m).map (fun i => hybVal R cs (true, i))).sum := by
    have hle := int_sum_map_le (List.finRange m)
      (fun i => if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6)
      (fun i => hybVal R cs (true, i)) (fun i _ => hB_pt i)
    have hval : ((List.finRange m).map (fun i =>
        if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6)).sum =
        6 * ((m : Int) - (u : Int) + (f : Int)) := by
      rw [int_sum_filter_split (List.finRange m) isSB]
      have hz : (((List.finRange m).filter isSB).map (fun i =>
          if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6)).sum = 0 := by
        have : ((List.finRange m).filter isSB).map (fun i =>
            if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6) =
            ((List.finRange m).filter isSB).map (fun _ => (0 : Int)) := by
          apply List.map_congr_left; intro i hi; simp [(List.mem_filter.mp hi).2]
        rw [this, int_sum_map_const]; simp
      have hrest := int_sum_filter_split ((List.finRange m).filter (fun i => !isSB i))
        (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))
        (fun i => if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6)
      have h12 : ((((List.finRange m).filter (fun i => !isSB i)).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))).map
            (fun i => if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6)).sum =
          (((List.finRange m).filter (fun i => !isSB i)).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))).length * 12 := by
        rw [show (((List.finRange m).filter (fun i => !isSB i)).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))).map
              (fun i => if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6) =
            (((List.finRange m).filter (fun i => !isSB i)).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))).map (fun _ => (12 : Int)) from
          List.map_congr_left (fun i hi => by
            have h1 := (List.mem_filter.mp (List.mem_filter.mp hi).1).2
            have h2 := (List.mem_filter.mp hi).2
            simp at h1; simp [h1, h2]), int_sum_map_const]
      have h6 : ((((List.finRange m).filter (fun i => !isSB i)).filter (fun i => !(isSB (prevPos hm2 i) && isSB (nextPos hm2 i)))).map
            (fun i => if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6)).sum =
          (((List.finRange m).filter (fun i => !isSB i)).filter (fun i => !(isSB (prevPos hm2 i) && isSB (nextPos hm2 i)))).length * 6 := by
        rw [show (((List.finRange m).filter (fun i => !isSB i)).filter (fun i => !(isSB (prevPos hm2 i) && isSB (nextPos hm2 i)))).map
              (fun i => if isSB i then (0 : Int) else if isSB (prevPos hm2 i) && isSB (nextPos hm2 i) then 12 else 6) =
            (((List.finRange m).filter (fun i => !isSB i)).filter (fun i => !(isSB (prevPos hm2 i) && isSB (nextPos hm2 i)))).map (fun _ => (6 : Int)) from
          List.map_congr_left (fun i hi => by
            have h1 : isSB i = false := by
              cases h : isSB i; · rfl
              · have := (List.mem_filter.mp (List.mem_filter.mp hi).1).2; rw [h] at this; cases this
            have h2 : (isSB (prevPos hm2 i) && isSB (nextPos hm2 i)) = false := by
              cases h : isSB (prevPos hm2 i) && isSB (nextPos hm2 i); · rfl
              · have := (List.mem_filter.mp hi).2; rw [h] at this; cases this
            rw [h1, h2]; rfl), int_sum_map_const]
      have hfeq : ((List.finRange m).filter (fun i => !isSB i)).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i)) =
          (List.finRange m).filter (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i)) := by
        rw [List.filter_filter]; apply List.filter_congr; intro i _
        cases hp : isSB (prevPos hm2 i)
        · simp
        · cases hs : isSB i
          · simp
          · have := hSB_nc (prevPos hm2 i) hp; rw [(prev_next_cancel hm2 i).2] at this; rw [hs] at this; cases this
      have hp1 := filter_len_add (xs := List.finRange m) isSB
      rw [List.length_finRange] at hp1
      have hp2 := filter_len_add (xs := (List.finRange m).filter (fun i => !isSB i))
        (fun i => isSB (prevPos hm2 i) && isSB (nextPos hm2 i))
      rw [hfeq] at hp2
      change (((List.finRange m).filter isSB).map _).sum + _ = _
      rw [hz, hrest, h12, h6, hfeq]; omega
    omega
  have huf : 2 * u ≤ (m - u) + f := double_count_flanked hm3 isSB hSB_nc
  have hB_4m : 4 * (m : Int) ≤ ((List.finRange m).map (fun i => hybVal R cs (true, i))).sum := by
    have hu_le : u ≤ m := by have := List.length_filter_le isSB (List.finRange m); rwa [List.length_finRange] at this
    omega
  -- Side A: only unmarked double singles give -6, nonconsecutive -> >= -6*(m/2)
  let isNegA : Fin m → Bool := fun i => decide (isSinglePos cs false i = true ∧ isMkPos R cs (false, i) = false ∧ posD R false i = 2)
  have hNegA_nc : ∀ i : Fin m, isNegA i = true → isNegA (nextPos hm2 i) = false := by
    intro i hi
    obtain ⟨hSi, hmi, hd2⟩ := decide_eq_true_eq.mp hi
    have hunc : ¬ ∃ x : Z5, x ∈ posPal R false i ∧ x + 2 ∈ posPal R false i := fun ⟨x, hx, hx2⟩ => by
      obtain ⟨C, hC, _, hpC⟩ := (isSinglePos_iff hsub hclo hpw false i).mp hSi
      have hmkT : isMarked R C = true := List.any_eq_true.mpr ⟨(false, i), hpC, decide_eq_true ⟨x, hx, hx2⟩⟩
      rw [isMkPos_iff hsub hclo hpw hC hpC, hmkT] at hmi; cases hmi
    obtain ⟨x, _, _, hnext⟩ := double_single_unconstr_nbrs hm3 hsub hclo hpw hSi hd2 hunc
    have hle1 : posD R false (nextPos hm2 i) ≤ 1 := posD_le1_of_single_color (fun y hy => by simpa using hnext y hy)
    cases hn : isNegA (nextPos hm2 i)
    · rfl
    · have hd2' := (decide_eq_true_eq.mp hn).2.2; omega
  have hA_pt : ∀ i : Fin m, (if isNegA i then (-6 : Int) else 0) ≤ hybVal R cs (false, i) := by
    intro i; unfold hybVal
    by_cases h0 : posD R false i = 0
    · simp only [h0, ↓reduceIte]; split <;> omega
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < posD R false i := by omega
      obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (false, i) hpos
      rw [isMkPos_iff hsub hclo hpw hC hpC]
      cases hmk : isMarked R C
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd2 : posD R false i ≤ 2 := posD_le2_of_unmarked hmk hpC
        by_cases h1 : (posSet C).length = 1
        · have hSi : isSinglePos cs false i = true := (isSinglePos_iff hsub hclo hpw false i).mpr ⟨C, hC, h1, hpC⟩
          have hcs1 : compSize cs (false, i) = 1 := by rw [compSize_eq hsub hclo hpw hC hpC, h1]
          rw [hcs1]; unfold charge6; simp only [↓reduceIte]
          by_cases hd_eq2 : posD R false i = 2
          · have hng : isNegA i = true := decide_eq_true ⟨hSi, by rw [isMkPos_iff hsub hclo hpw hC hpC, hmk], hd_eq2⟩
            simp [hng, hd_eq2]
          · change (if isNegA i = true then (-6 : Int) else 0) ≤ 30 - 6 * (posD R false i : Int) - 24
            have hngF : isNegA i = false := by
              cases hn : isNegA i; · rfl
              · exact False.elim (hd_eq2 (decide_eq_true_eq.mp hn).2.2)
            simp only [hngF, Bool.false_eq_true, ↓reduceIte]; omega
        · have hge1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
          have hch_le : charge6 (compSize cs (false, i)) ≤ 12 := by
            rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_le_12 (by omega)
          change (if isNegA i = true then (-6 : Int) else 0) ≤ 30 - 6 * (posD R false i : Int) - charge6 (compSize cs (false, i))
          have hngF : isNegA i = false := by
            cases hn : isNegA i; · rfl
            · obtain ⟨D, hD, h1D, hpD⟩ := (isSinglePos_iff hsub hclo hpw false i).mp (decide_eq_true_eq.mp hn).1
              have hDC := pos_uniq_comp hsub hclo hpw hD hC hpD hpC; subst hDC; exact False.elim (h1 h1D)
          simp only [hngF, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have := posD_le_5 R false i; split <;> omega
  have hA_sum : -6 * ((m / 2 : Nat) : Int) ≤ ((List.finRange m).map (fun i => hybVal R cs (false, i))).sum := by
    have hle := int_sum_map_le (List.finRange m) (fun i => if isNegA i then (-6 : Int) else 0)
      (fun i => hybVal R cs (false, i)) (fun i _ => hA_pt i)
    have hval : ((List.finRange m).map (fun i => if isNegA i then (-6 : Int) else 0)).sum =
        -6 * (((List.finRange m).filter isNegA).length : Int) := by
      rw [int_sum_filter_split (List.finRange m) isNegA]
      have h1 : (((List.finRange m).filter isNegA).map (fun i => if isNegA i then (-6 : Int) else 0)).sum =
          (((List.finRange m).filter isNegA).length : Int) * (-6) := by
        rw [show _ = ((List.finRange m).filter isNegA).map (fun _ => (-6 : Int)) from
          List.map_congr_left (fun i hi => by simp [(List.mem_filter.mp hi).2]), int_sum_map_const]
      have h2 : (((List.finRange m).filter (fun i => !isNegA i)).map (fun i => if isNegA i then (-6 : Int) else 0)).sum = 0 := by
        rw [show _ = ((List.finRange m).filter (fun i => !isNegA i)).map (fun _ => (0 : Int)) from
          List.map_congr_left (fun i hi => by have := (List.mem_filter.mp hi).2; simp at this; simp [this]), int_sum_map_const]; simp
      omega
    have hnc_le := nonconsec_card_le_half hm3 hodd isNegA hNegA_nc
    omega
  rw [allPos_sum_split] at hhyb
  have hc_int : (c : Int) ≤ (cs.length : Int) := by exact_mod_cast hc_le
  omega

/-! ## Case 2: `a = b = 2` (per-side contribution >= 12 in 6x units) -/

private theorem posD_le_sub_one_of_forb {m : Nat} {R : List (Vtx m)} {s : Bool} {i : Fin m}
    {allowed : List Z5} (hsub : ∀ x ∈ posPal R s i, x ∈ allowed)
    {y : Z5} (hy_in : y ∈ allowed) (hy_out : y ∉ posPal R s i) :
    posD R s i + 1 ≤ allowed.length := by
  have hnd : (y :: posPal R s i).Nodup := List.nodup_cons.mpr ⟨hy_out, posPal_nodup R s i⟩
  have hle := nodup_len_le_of_subset hnd (fun z hz => by
    simp at hz; rcases hz with rfl | hz; exact hy_in; exact hsub z hz)
  simpa [posD] using hle

private theorem alt_path_endpoints {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (i0 : Fin m) (u0 v0 : Z5) (huv0 : u0 ≠ v0)
    (pal : Fin m → List Z5)
    (hex : ∀ j : Fin m, j ≠ i0 → ∃ x, x ∈ pal j ∧ (x = u0 ∨ x = v0))
    (hne : ∀ j : Fin m, j ≠ i0 → nextPos (by omega) j ≠ i0 →
      ∀ x ∈ pal j, ∀ y ∈ pal (nextPos (by omega) j), x ≠ y) :
    ∃ c1 : Z5, (c1 = u0 ∨ c1 = v0) ∧
      c1 ∈ pal (nextPos (by omega) i0) ∧
      (if c1 = u0 then v0 else u0) ∈ pal (prevPos (by omega) i0) := by
  have hm2 : 2 ≤ m := by omega
  have hstep_ne : ∀ t : Nat, 1 ≤ t → t ≤ m - 1 → stepFwd hm2 i0 t ≠ i0 := fun t h1 h2 e => by
    have hv := congrArg Fin.val e; rw [stepFwd_val] at hv
    by_cases hlt : i0.val + t < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i0.val + t = (i0.val + t - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  obtain ⟨c1, hc1_mem, hc1_uv⟩ := hex (stepFwd hm2 i0 1) (hstep_ne 1 (by omega) (by omega))
  have halt : ∀ t : Nat, 1 ≤ t → t ≤ m - 1 →
      (t % 2 = 1 → c1 ∈ pal (stepFwd hm2 i0 t)) ∧
      (t % 2 = 0 → (if c1 = u0 then v0 else u0) ∈ pal (stepFwd hm2 i0 t)) := by
    intro t; induction t with
    | zero => intro h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
    | succ t ih =>
      intro _ h2
      cases t with
      | zero => exact ⟨fun _ => hc1_mem, fun h => by cases h⟩
      | succ t' =>
        have h1t : 1 ≤ t' + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have h2t : t' + 1 ≤ m - 1 := Nat.le_of_succ_le h2
        have hih := ih h1t h2t
        have hne_cur := hstep_ne (t' + 1) h1t h2t
        have hne_nxt := hstep_ne (t' + 2) (Nat.succ_le_succ (Nat.zero_le _)) h2
        obtain ⟨x, hx, hxuv⟩ := hex (stepFwd hm2 i0 (t' + 2)) hne_nxt
        have hne_p : ∀ y ∈ pal (stepFwd hm2 i0 (t' + 1)), y ≠ x := fun y hy => hne _ hne_cur hne_nxt y hy x hx
        constructor
        · intro hpar
          have hy := hih.2 (by omega)
          have hne_xy := hne_p _ hy
          have hxc1 : x = c1 := by
            rcases hc1_uv with hcu | hcv
            · rw [ite_eq_left hcu] at hne_xy
              rcases hxuv with rfl | rfl
              · exact hcu.symm
              · exact False.elim (hne_xy rfl)
            · have hnc : c1 ≠ u0 := fun e => huv0 (e.symm.trans hcv)
              rw [ite_eq_right hnc] at hne_xy
              rcases hxuv with rfl | rfl
              · exact False.elim (hne_xy rfl)
              · exact hcv.symm
          exact hxc1 ▸ hx
        · intro hpar
          have hy := hih.1 (by omega)
          have hne_xy := hne_p _ hy
          have hxoth : x = if c1 = u0 then v0 else u0 := by
            rcases hc1_uv with hcu | hcv
            · rw [ite_eq_left hcu]
              rcases hxuv with rfl | rfl
              · exact False.elim (hne_xy hcu)
              · rfl
            · have hnc : c1 ≠ u0 := fun e => huv0 (e.symm.trans hcv)
              rw [ite_eq_right hnc]
              rcases hxuv with rfl | rfl
              · rfl
              · exact False.elim (hne_xy hcv)
          exact hxoth ▸ hx
  have hlast_eq : stepFwd hm2 i0 (m - 1) = prevPos hm2 i0 := by
    apply nextPos_inj hm2
    have hsm : nextPos hm2 (stepFwd hm2 i0 (m - 1)) = stepFwd hm2 i0 m := by
      have hm_eq : m - 1 + 1 = m := by omega
      have harg : stepFwd hm2 i0 (m - 1 + 1) = stepFwd hm2 i0 m := congrArg (stepFwd hm2 i0) hm_eq
      exact harg
    rw [hsm, (prev_next_cancel hm2 i0).2]
    apply Fin.ext; rw [stepFwd_val, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
  refine ⟨c1, hc1_uv, hc1_mem, ?_⟩
  rw [← hlast_eq]; exact (halt (m - 1) (by omega) (by omega)).2 (by omega)

private theorem cut_side_b2_ge12 {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1)
    {R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    (s : Bool) (hsing_len : (singCol R cs s).length = 2)
    (hother_len : (singCol R cs (!s)).length = 2) :
    12 ≤ ((List.finRange m).map (fun i => posVal R cs (s, i))).sum := by
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let allow := (List.finRange 5).filter (fun x => decide (x ∉ singCol R cs (!s)))
  have hallow_len : allow.length = 3 := by
    have h1 := filter_len_add (xs := List.finRange 5) (fun x => decide (x ∈ singCol R cs (!s)))
    have h2 : ((List.finRange 5).filter (fun x => decide (x ∈ singCol R cs (!s)))).length = 2 := by
      have heq := Nat.le_antisymm
        (nodup_len_le_of_subset ((List.nodup_finRange 5).filter _) (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2))
        (nodup_len_le_of_subset (singCol_nodup R cs (!s)) (fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩))
      exact heq.trans hother_len
    have h3 : (List.finRange 5).filter (fun x => !decide (x ∈ singCol R cs (!s))) = allow := by
      apply List.filter_congr; intro x _; by_cases hx : x ∈ singCol R cs (!s) <;> simp [hx]
    rw [List.length_finRange, h2, h3] at h1; omega
  have hpal_sub_allow : ∀ i x, x ∈ posPal R s i → x ∈ allow := fun i x hx =>
    List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true (fun hm' => sing_absent_other hsub hclo hm' i (by simpa using hx))⟩
  have hpal_le3 : ∀ i : Fin m, posD R s i ≤ 3 := fun i => by
    have := posD_le_compl_sing hsub hclo s i; omega
  have hlarge_ge0 : ∀ i : Fin m, isSinglePos cs s i = false → 0 < posD R s i → 0 ≤ posVal R cs (s, i) := by
    intro i hns hpos
    obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (s, i) hpos
    have hge2 : 2 ≤ (posSet C).length := by
      have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
      by_cases he : (posSet C).length = 1
      · have hst : isSinglePos cs s i = true := (isSinglePos_iff hsub hclo hpw s i).mpr ⟨C, hC, he, hpC⟩
        rw [hns] at hst; cases hst
      · omega
    have hch : charge6 (compSize cs (s, i)) ≤ 12 := by
      rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_le_12 hge2
    unfold posVal; simp only [show posD R s i ≠ 0 by omega, ↓reduceIte]
    have := hpal_le3 i; omega
  have hlarge_d2_ge6 : ∀ i : Fin m, isSinglePos cs s i = false → 0 < posD R s i → posD R s i ≤ 2 →
      6 ≤ posVal R cs (s, i) := by
    intro i hns hpos hd2
    obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (s, i) hpos
    have hge2 : 2 ≤ (posSet C).length := by
      have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
      by_cases he : (posSet C).length = 1
      · have hst : isSinglePos cs s i = true := (isSinglePos_iff hsub hclo hpw s i).mpr ⟨C, hC, he, hpC⟩
        rw [hns] at hst; cases hst
      · omega
    have hch : charge6 (compSize cs (s, i)) ≤ 12 := by
      rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_le_12 hge2
    unfold posVal; simp only [show posD R s i ≠ 0 by omega, ↓reduceIte]; omega
  have hsing_ge : ∀ i : Fin m, isSinglePos cs s i = true →
      (if posD R s i = 2 then (-6 : Int) else 0) ≤ posVal R cs (s, i) := by
    intro i hS
    have ⟨hcs1, hpos⟩ := isSinglePos_compSize hsub hclo hpw hS
    have hle2 : posD R s i ≤ 2 := Nat.le_trans (posD_le_singCol hsub hclo hpw hS) (by omega)
    unfold posVal; simp only [show posD R s i ≠ 0 by omega, ↓reduceIte, hcs1, charge6]
    split <;> omega
  have hsing_pair : ∃ u v : Z5, u ≠ v ∧ ∀ z, z ∈ singCol R cs s ↔ z = u ∨ z = v := by
    cases h : singCol R cs s with
    | nil => simp [h] at hsing_len
    | cons u r1 =>
      cases r1 with
      | nil => simp [h] at hsing_len
      | cons v r2 =>
        cases r2 with
        | nil =>
          have hnd := singCol_nodup R cs s; rw [h] at hnd
          exact ⟨u, v, by simp at hnd; exact hnd, fun z => by simp⟩
        | cons _ _ => simp [h] at hsing_len
  obtain ⟨u0, v0, huv0, hsing_iff⟩ := hsing_pair
  have hsingle_exists : ∃ i0 : Fin m, isSinglePos cs s i0 = true := by
    have hu_in : u0 ∈ singCol R cs s := (hsing_iff u0).mpr (.inl rfl)
    obtain ⟨C, hC, h1, ⟨s', i0⟩, hp, hs', _⟩ := (mem_singCol_iff R cs s u0).mp hu_in
    subst hs'
    exact ⟨i0, (isSinglePos_iff hsub hclo hpw s' i0).mpr ⟨C, hC, h1, hp⟩⟩
  let isEmp : Fin m → Bool := fun i => decide (posD R s i = 0)
  let isDbl : Fin m → Bool := fun i => decide (isSinglePos cs s i = true ∧ posD R s i = 2)
  let z := ((List.finRange m).filter isEmp).length
  have hge_base : 30 * (z : Int) - 6 * (((List.finRange m).filter isDbl).length : Int) ≤
      ((List.finRange m).map (fun i => posVal R cs (s, i))).sum := by
    have hpt : ∀ i : Fin m,
        (if isEmp i then (30 : Int) else if isDbl i then -6 else 0) ≤ posVal R cs (s, i) := by
      intro i
      by_cases h0 : posD R s i = 0
      · simp [isEmp, h0, posVal]
      · simp only [isEmp, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hS : isSinglePos cs s i
        · simp only [isDbl, hS, Bool.false_eq_true, false_and, decide_false, ↓reduceIte]
          exact hlarge_ge0 i hS (by omega)
        · have := hsing_ge i hS
          by_cases hd2 : posD R s i = 2
          · simp only [isDbl, hS, hd2, and_self, decide_true, ↓reduceIte]; simpa [hd2] using this
          · simp only [isDbl, hS, hd2, and_false, decide_false]; simpa [hd2] using this
    have hle := int_sum_map_le (List.finRange m)
      (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0)
      (fun i => posVal R cs (s, i)) (fun i _ => hpt i)
    have hval : ((List.finRange m).map (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0)).sum =
        30 * (z : Int) - 6 * (((List.finRange m).filter isDbl).length : Int) := by
      rw [int_sum_filter_split (List.finRange m) isEmp]
      have h30 : (((List.finRange m).filter isEmp).map (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0)).sum = (z : Int) * 30 := by
        rw [show ((List.finRange m).filter isEmp).map (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0) =
            ((List.finRange m).filter isEmp).map (fun _ => (30 : Int)) from
          List.map_congr_left (fun i hi => by simp [(List.mem_filter.mp hi).2]), int_sum_map_const]
      have hrest := int_sum_filter_split ((List.finRange m).filter (fun i => !isEmp i)) isDbl
        (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0)
      have hdeq : ((List.finRange m).filter (fun i => !isEmp i)).filter isDbl = (List.finRange m).filter isDbl := by
        rw [List.filter_filter]; apply List.filter_congr; intro i _
        cases hd : isDbl i
        · simp
        · have ⟨hS, hd2⟩ := decide_eq_true_eq.mp hd
          simp [isEmp, hd2]
      have hm6 : ((((List.finRange m).filter (fun i => !isEmp i)).filter isDbl).map
            (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0)).sum =
          (((List.finRange m).filter isDbl).length : Int) * (-6) := by
        rw [hdeq, show ((List.finRange m).filter isDbl).map
              (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0) =
            ((List.finRange m).filter isDbl).map (fun _ => (-6 : Int)) from
          List.map_congr_left (fun i hi => by
            have ⟨_, hd2⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
            simp [isEmp, hd2, (List.mem_filter.mp hi).2]), int_sum_map_const]
      have h0s : ((((List.finRange m).filter (fun i => !isEmp i)).filter (fun i => !isDbl i)).map
            (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0)).sum = 0 := by
        rw [show (((List.finRange m).filter (fun i => !isEmp i)).filter (fun i => !isDbl i)).map
              (fun i => if isEmp i then (30 : Int) else if isDbl i then -6 else 0) =
            (((List.finRange m).filter (fun i => !isEmp i)).filter (fun i => !isDbl i)).map (fun _ => (0 : Int)) from
          List.map_congr_left (fun i hi => by
            have h1 := (List.mem_filter.mp (List.mem_filter.mp hi).1).2
            have h2 := (List.mem_filter.mp hi).2
            simp at h1 h2; simp [h1, h2]), int_sum_map_const]; simp
      rw [h30, hrest, hm6, h0s]; omega
    omega
  have hdbl_has_pair : ∀ i, isDbl i = true → u0 ∈ posPal R s i ∧ v0 ∈ posPal R s i := fun i hi => by
    obtain ⟨hS, hd2⟩ := decide_eq_true_eq.mp hi
    have hsub_uv : ∀ x ∈ posPal R s i, x = u0 ∨ x = v0 := fun x hx => (hsing_iff x).mp (pal_sub_singCol hsub hclo hpw hS hx)
    constructor
    · exact Classical.byContradiction (fun hn => by
        have := nodup_len_le_of_subset (ys := [v0]) (posPal_nodup R s i)
          (fun x hx => by simp; exact (hsub_uv x hx).resolve_left (fun e => hn (e ▸ hx)))
        simp at this; unfold posD at hd2; omega)
    · exact Classical.byContradiction (fun hn => by
        have := nodup_len_le_of_subset (ys := [u0]) (posPal_nodup R s i)
          (fun x hx => by simp; exact (hsub_uv x hx).resolve_right (fun e => hn (e ▸ hx)))
        simp at this; unfold posD at hd2; omega)
  by_cases hcon : v0 = u0 + 2 ∨ u0 = v0 + 2
  · -- Constrained pair: at most 1 double single
    have hdbl_le1 : ((List.finRange m).filter isDbl).length ≤ 1 := by
      cases hf : (List.finRange m).filter isDbl with
      | nil => simp
      | cons i1 r1 =>
        cases r1 with
        | nil => simp
        | cons i2 _ =>
          have h1 : isDbl i1 = true := (List.mem_filter.mp (by rw [hf]; simp : i1 ∈ (List.finRange m).filter isDbl)).2
          have h2 : isDbl i2 = true := (List.mem_filter.mp (by rw [hf]; simp : i2 ∈ (List.finRange m).filter isDbl)).2
          have hnd := (List.nodup_finRange m).filter isDbl; rw [hf] at hnd
          have hne12 : i1 ≠ i2 := by simp at hnd; exact hnd.1.1
          have ⟨hS1, _⟩ := decide_eq_true_eq.mp h1
          have ⟨hS2, _⟩ := decide_eq_true_eq.mp h2
          have ⟨hu1, hv1⟩ := hdbl_has_pair i1 h1
          have ⟨hu2, hv2⟩ := hdbl_has_pair i2 h2
          rcases hcon with rfl | rfl
          · exact False.elim (hne12 (double_same_constr_unique hodd hsub hclo hpw hS1 hS2 ⟨hu1, hv1⟩ ⟨hu2, hv2⟩))
          · exact False.elim (hne12 (double_same_constr_unique hodd hsub hclo hpw hS1 hS2 ⟨hv1, hu1⟩ ⟨hv2, hu2⟩))
    by_cases hz1 : 1 ≤ z
    · omega
    · -- z = 0, constrained pair: no 3 consecutive singles -> >= m/3 large positions, each >= 4
      have hno_emp : ∀ i : Fin m, 0 < posD R s i := fun i => Classical.byContradiction (fun hle => by
        have hmem : i ∈ (List.finRange m).filter isEmp := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (by omega)⟩
        have hpos : 0 < z := List.length_pos_of_mem hmem; omega)
      let isL : Fin m → Bool := fun i => !isSinglePos cs s i
      have hno3 : ∀ i : Fin m, isL i = true ∨ isL (nextPos hm2 i) = true ∨ isL (nextPos hm2 (nextPos hm2 i)) = true := by
        intro i; apply Classical.byContradiction; intro hno
        have hS0 : isSinglePos cs s i = true := by cases h : isSinglePos cs s i; exact False.elim (hno (.inl (by simp [isL, h]))); rfl
        have hS1 : isSinglePos cs s (nextPos hm2 i) = true := by cases h : isSinglePos cs s (nextPos hm2 i); exact False.elim (hno (.inr (.inl (by simp [isL, h])))); rfl
        have hS2 : isSinglePos cs s (nextPos hm2 (nextPos hm2 i)) = true := by cases h : isSinglePos cs s (nextPos hm2 (nextPos hm2 i)); exact False.elim (hno (.inr (.inr (by simp [isL, h])))); rfl
        have hpick_s : ∀ j, isSinglePos cs s j = true → ∃ x, x ∈ posPal R s j ∧ (x = u0 ∨ x = v0) := fun j hj => by
          have hp := (isSinglePos_compSize hsub hclo hpw hj).2
          cases hq : posPal R s j with
          | nil => simp [posD, hq] at hp
          | cons x _ =>
            have hxm : x ∈ posPal R s j := by rw [hq]; simp
            exact ⟨x, by simp, (hsing_iff x).mp (pal_sub_singCol hsub hclo hpw hj hxm)⟩
        obtain ⟨c0, hc0, h0uv⟩ := hpick_s i hS0
        obtain ⟨c1, hc1, h1uv⟩ := hpick_s (nextPos hm2 i) hS1
        obtain ⟨c2, hc2, h2uv⟩ := hpick_s (nextPos hm2 (nextPos hm2 i)) hS2
        have hne01 : c0 ≠ c1 := fun e => nbr_out_of_single hm3 hsub hclo hpw hS0 (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) hc0 (e ▸ hc1)
        have hne12 : c1 ≠ c2 := fun e => nbr_out_of_single hm3 hsub hclo hpw hS1 (next_ne_self hm3 _).symm (.inl (fwdDist_prev_next hm2 _).2) hc1 (e ▸ hc2)
        have hforb : ∀ (a : Fin m) (xa xb : Z5), isSinglePos cs s a = true →
            xa ∈ posPal R s a → xb ∈ posPal R s (nextPos hm2 a) → xb ≠ shift3 s xa := by
          intro a xa xb hSa hxa hxb heq
          obtain ⟨Ca, hCa, h1a, hpa⟩ := (isSinglePos_iff hsub hclo hpw s a).mp hSa
          have h1 := pos_all_in_comp hsub hclo hCa hpa hxa
          have h2 := hclo Ca hCa _ h1 _ ((mem_posPal_iff R s (nextPos hm2 a) xb).mp hxb)
            (Or.inr (Or.inr (Or.inr ⟨rfl, (next_ne_self hm3 a).symm, Or.inl ⟨by simp [(fwdDist_prev_next hm2 a).2], heq⟩⟩)))
          have hle := nodup_len_le_of_subset (ys := posSet Ca)
            (by simp [show (s, a) ≠ (s, nextPos hm2 a) from fun q => next_ne_self hm3 a (congrArg Prod.snd q).symm] : ([(s, a), (s, nextPos hm2 a)]).Nodup)
            (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpa; exact (mem_posSet_iff Ca _).mpr ⟨xb, h2⟩)
          simp at hle; omega
        have hf01 := hforb i c0 c1 hS0 hc0 hc1
        have hf12 := hforb (nextPos hm2 i) c1 c2 hS1 hc1 hc2
        cases hs : s <;> rcases hcon with rfl | rfl <;>
          rcases h0uv with rfl | rfl <;> rcases h1uv with rfl | rfl <;> rcases h2uv with rfl | rfl <;>
          simp_all [shift3, z5_add2_sub2]
      have hL3 := triple_hits_large hm3 isL hno3
      have hL_ge4 : ∀ i : Fin m, isL i = true → 4 ≤ posVal R cs (s, i) := by
        intro i hi
        have hns : isSinglePos cs s i = false := by simpa [isL] using hi
        have hpos := hno_emp i
        obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (s, i) hpos
        have hge2 : 2 ≤ (posSet C).length := by
          have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
          by_cases he : (posSet C).length = 1
          · have hst : isSinglePos cs s i = true := (isSinglePos_iff hsub hclo hpw s i).mpr ⟨C, hC, he, hpC⟩
            rw [hns] at hst; cases hst
          · omega
        by_cases hge3 : 3 ≤ (posSet C).length
        · have hch : charge6 (compSize cs (s, i)) = 8 := by
            rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_eq_8 hge3
          unfold posVal; simp only [show posD R s i ≠ 0 by omega, ↓reduceIte, hch]
          have := hpal_le3 i; omega
        · have hs2 : (posSet C).length = 2 := by omega
          have hex_out : (s, prevPos hm2 i) ∉ posSet C ∨ (s, nextPos hm2 i) ∉ posSet C := by
            by_cases hp1 : (s, prevPos hm2 i) ∈ posSet C
            · right; intro hn1
              have hnd3 : ([(s, i), (s, prevPos hm2 i), (s, nextPos hm2 i)] : List (Bool × Fin m)).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
                exact ⟨⟨fun e => prev_ne_self hm3 i (congrArg Prod.snd e).symm,
                        fun e => next_ne_self hm3 i (congrArg Prod.snd e).symm⟩,
                       fun e => prev_ne_next hm3 i (congrArg Prod.snd e), by simp⟩
              have hle := nodup_len_le_of_subset (ys := posSet C) hnd3 (fun w hw => by
                simp at hw; rcases hw with rfl | rfl | rfl <;> assumption)
              simp at hle; omega
            · exact Or.inl hp1
          have hforb_y : ∃ y : Z5, y ∈ allow ∧ y ∉ posPal R s i := by
            rcases hex_out with hp_out | hn_out
            · cases hp' : posPal R s (prevPos hm2 i) with
              | nil => have := hno_emp (prevPos hm2 i); simp [posD, hp'] at this
              | cons y _ =>
                exact ⟨y, hpal_sub_allow _ y (by rw [hp']; simp),
                  fun hyi => by
                    have hiC := pos_all_in_comp hsub hclo hC hpC hyi
                    have hjC := hclo C hC _ hiC _ ((mem_posPal_iff R s (prevPos hm2 i) y).mp (by rw [hp']; simp))
                      (Or.inr (Or.inr (Or.inl ⟨rfl, .inr (fwdDist_prev_next hm2 i).1, rfl⟩)))
                    exact hp_out ((mem_posSet_iff C _).mpr ⟨y, hjC⟩)⟩
            · cases hn' : posPal R s (nextPos hm2 i) with
              | nil => have := hno_emp (nextPos hm2 i); simp [posD, hn'] at this
              | cons y _ =>
                exact ⟨y, hpal_sub_allow _ y (by rw [hn']; simp),
                  fun hyi => by
                    have hiC := pos_all_in_comp hsub hclo hC hpC hyi
                    have hjC := hclo C hC _ hiC _ ((mem_posPal_iff R s (nextPos hm2 i) y).mp (by rw [hn']; simp))
                      (Or.inr (Or.inr (Or.inl ⟨rfl, .inl (fwdDist_prev_next hm2 i).2, rfl⟩)))
                    exact hn_out ((mem_posSet_iff C _).mpr ⟨y, hjC⟩)⟩
          obtain ⟨y, hya, hyout⟩ := hforb_y
          have hd2 := posD_le_sub_one_of_forb (hpal_sub_allow i) hya hyout
          have := hlarge_d2_ge6 i hns hpos (by omega); omega
      have hpt : ∀ i : Fin m, (if isL i then (4 : Int) else if isDbl i then -6 else 0) ≤ posVal R cs (s, i) := by
        intro i; cases hL : isL i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hS : isSinglePos cs s i = true := by simpa [isL] using hL
          have := hsing_ge i hS
          by_cases hd2 : posD R s i = 2
          · simp only [isDbl, hS, hd2, and_self, decide_true, ↓reduceIte]; simpa [hd2] using this
          · simp only [isDbl, hS, hd2, and_false, decide_false]; simpa [hd2] using this
        · simp only [↓reduceIte]; exact hL_ge4 i hL
      have hle := int_sum_map_le (List.finRange m)
        (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0)
        (fun i => posVal R cs (s, i)) (fun i _ => hpt i)
      have hval : ((List.finRange m).map (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0)).sum =
          4 * (((List.finRange m).filter isL).length : Int) - 6 * (((List.finRange m).filter isDbl).length : Int) := by
        rw [int_sum_filter_split (List.finRange m) isL]
        have h4 : (((List.finRange m).filter isL).map (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0)).sum =
            (((List.finRange m).filter isL).length : Int) * 4 := by
          rw [show ((List.finRange m).filter isL).map (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0) =
              ((List.finRange m).filter isL).map (fun _ => (4 : Int)) from
            List.map_congr_left (fun i hi => by simp [(List.mem_filter.mp hi).2]), int_sum_map_const]
        have hrest := int_sum_filter_split ((List.finRange m).filter (fun i => !isL i)) isDbl
          (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0)
        have hdeq : ((List.finRange m).filter (fun i => !isL i)).filter isDbl = (List.finRange m).filter isDbl := by
          rw [List.filter_filter]; apply List.filter_congr; intro i _
          cases hd : isDbl i; · simp
          · have ⟨hS, _⟩ := decide_eq_true_eq.mp hd; simp [isL, hS]
        have hm6 : ((((List.finRange m).filter (fun i => !isL i)).filter isDbl).map
              (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0)).sum =
            (((List.finRange m).filter isDbl).length : Int) * (-6) := by
          rw [hdeq, show ((List.finRange m).filter isDbl).map (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0) =
              ((List.finRange m).filter isDbl).map (fun _ => (-6 : Int)) from
            List.map_congr_left (fun i hi => by
              have ⟨hS, _⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
              simp [isL, hS, (List.mem_filter.mp hi).2]), int_sum_map_const]
        have h0s : ((((List.finRange m).filter (fun i => !isL i)).filter (fun i => !isDbl i)).map
              (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0)).sum = 0 := by
          rw [show (((List.finRange m).filter (fun i => !isL i)).filter (fun i => !isDbl i)).map
                (fun i => if isL i then (4 : Int) else if isDbl i then -6 else 0) =
              (((List.finRange m).filter (fun i => !isL i)).filter (fun i => !isDbl i)).map (fun _ => (0 : Int)) from
            List.map_congr_left (fun i hi => by
              have h1 : isL i = false := by simpa using (List.mem_filter.mp (List.mem_filter.mp hi).1).2
              have h2 : isDbl i = false := by simpa using (List.mem_filter.mp hi).2
              rw [h1, h2]; rfl), int_sum_map_const]; simp
        rw [h4, hrest, hm6, h0s]; omega
      omega
  · -- Unconstrained pair: every double single needs an empty neighbour!
    have hdbl_emp : ∀ i : Fin m, isDbl i = true → isEmp (prevPos hm2 i) = true ∨ isEmp (nextPos hm2 i) = true := by
      intro i hi
      obtain ⟨hS, hd2⟩ := decide_eq_true_eq.mp hi
      have hunc : ¬ ∃ x : Z5, x ∈ posPal R s i ∧ x + 2 ∈ posPal R s i := fun ⟨x, hx, hx2⟩ => by
        have h1 := (hsing_iff x).mp (pal_sub_singCol hsub hclo hpw hS hx)
        have h2 := (hsing_iff (x + 2)).mp (pal_sub_singCol hsub hclo hpw hS hx2)
        rcases h1 with rfl | rfl <;> rcases h2 with he | he
        · exact z5_add2_ne x he
        · exact hcon (.inl he.symm)
        · exact hcon (.inr he.symm)
        · exact z5_add2_ne x he
      obtain ⟨x, ⟨hx0, hx1⟩, hprev, hnext⟩ := double_single_unconstr_nbrs hm3 hsub hclo hpw hS hd2 hunc
      apply Classical.byContradiction; intro hne_emp
      have hp_pos : 0 < posD R s (prevPos hm2 i) := by
        cases h : isEmp (prevPos hm2 i); · have := of_decide_eq_false h; omega
        · exact False.elim (hne_emp (.inl h))
      have hn_pos : 0 < posD R s (nextPos hm2 i) := by
        cases h : isEmp (nextPos hm2 i); · have := of_decide_eq_false h; omega
        · exact False.elim (hne_emp (.inr h))
      have hp_mem : (if s = false then x + 2 else x + 4) ∈ allow := by
        cases h : posPal R s (prevPos hm2 i) with
        | nil => simp [posD, h] at hp_pos
        | cons y _ => exact hpal_sub_allow _ _ (by rw [← hprev y (by rw [h]; simp), h]; simp)
      have hn_mem : (if s = false then x + 4 else x + 2) ∈ allow := by
        cases h : posPal R s (nextPos hm2 i) with
        | nil => simp [posD, h] at hn_pos
        | cons y _ => exact hpal_sub_allow _ _ (by rw [← hnext y (by rw [h]; simp), h]; simp)
      have hx0_mem : x ∈ allow := hpal_sub_allow i x hx0
      have hx1_mem : x + 1 ∈ allow := hpal_sub_allow i (x + 1) hx1
      have hnd4 : ([x, x + 1, x + 2, x + 4] : List Z5).Nodup := z5_nodup4 x
      have hle4 := nodup_len_le_of_subset (ys := allow) hnd4 (fun w hw => by
        cases hs : s <;> simp only [hs, ↓reduceIte, Bool.true_eq_false] at hp_mem hn_mem <;>
          simp at hw <;> rcases hw with rfl | rfl | rfl | rfl <;> assumption)
      simp at hle4; omega
    by_cases hz1 : 1 ≤ z
    · -- (# double singles) <= 2*z => 30z - 12z = 18z >= 18 >= 12
      have hdbl_le2z : ((List.finRange m).filter isDbl).length ≤ 2 * z := by
        let E := (List.finRange m).filter isEmp
        have hsub_u : ∀ i ∈ (List.finRange m).filter isDbl, i ∈ E.map (nextPos hm2) ++ E.map (prevPos hm2) := by
          intro i hi; rcases hdbl_emp i (List.mem_filter.mp hi).2 with hp | hn
          · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨prevPos hm2 i, List.mem_filter.mpr ⟨List.mem_finRange _, hp⟩, (prev_next_cancel hm2 i).2⟩))
          · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨nextPos hm2 i, List.mem_filter.mpr ⟨List.mem_finRange _, hn⟩, (prev_next_cancel hm2 i).1⟩))
        have hle := nodup_len_le_of_subset ((List.nodup_finRange m).filter isDbl) hsub_u
        rw [List.length_append, List.length_map, List.length_map] at hle; change _ ≤ 2 * E.length; omega
      omega
    · -- z = 0, unconstrained pair: all singles have d=1 (posVal = 0)
      have hno_emp : ∀ i : Fin m, 0 < posD R s i := fun i => Classical.byContradiction (fun hle => by
        have hmem : i ∈ (List.finRange m).filter isEmp := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (by omega)⟩
        have hpos : 0 < z := List.length_pos_of_mem hmem; omega)
      have hno_dbl : ∀ i : Fin m, isDbl i = false := fun i => by
        cases h : isDbl i; · rfl
        · rcases hdbl_emp i h with hp | hn
          · have := decide_eq_true_eq.mp hp; have := hno_emp (prevPos hm2 i); omega
          · have := decide_eq_true_eq.mp hn; have := hno_emp (nextPos hm2 i); omega
      let isL : Fin m → Bool := fun i => !isSinglePos cs s i
      have hL_nonempty : 1 ≤ ((List.finRange m).filter isL).length := by
        apply Classical.byContradiction; intro h0
        have hallS : ∀ i : Fin m, isSinglePos cs s i = true := fun i =>
          Classical.byContradiction (fun hns => by
            have hns' : isSinglePos cs s i = false := by cases h : isSinglePos cs s i <;> simp_all
            have hmem : i ∈ (List.finRange m).filter isL := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [isL, hns']⟩
            have := List.length_pos_of_mem hmem; omega)
        let col : Fin m → Z5 := fun i =>
          Classical.choose (show ∃ x, x ∈ posPal R s i from by
            have hp := hno_emp i; cases h : posPal R s i with
            | nil => simp [posD, h] at hp
            | cons x _ => exact ⟨x, by simp⟩)
        have hcol : ∀ i, col i ∈ posPal R s i := fun i => Classical.choose_spec _
        exact odd_cycle_needs_three_colors hm3 hodd col
          (fun i heq => nbr_out_of_single hm3 hsub hclo hpw (hallS i) (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) (hcol i) (heq ▸ hcol (nextPos hm2 i)))
          ⟨u0, v0, fun i => (hsing_iff (col i)).mp (pal_sub_singCol hsub hclo hpw (hallS i) (hcol i))⟩
      by_cases hL2 : 2 ≤ ((List.finRange m).filter isL).length
      · -- At least 2 boundary large positions, each has d <= 2 hence posVal >= 6
        obtain ⟨i0, hi0⟩ := hsingle_exists
        let bdy : Fin m → Bool := fun i => isL i && (!isL (prevPos hm2 i) || !isL (nextPos hm2 i))
        have hbdy2 : 2 ≤ ((List.finRange m).filter bdy).length :=
          two_boundary_large hm3 isL hL2 ⟨i0, by simp [isL, hi0]⟩
        have hbdy_ge6 : ∀ i : Fin m, bdy i = true → 6 ≤ posVal R cs (s, i) := by
          intro i hb
          obtain ⟨hLi, hnb⟩ := (Bool.and_eq_true _ _).mp hb
          have hns : isSinglePos cs s i = false := by simpa [isL] using hLi
          have hpos := hno_emp i
          obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (s, i) hpos
          have hex_y : ∃ y : Z5, y ∈ allow ∧ y ∉ posPal R s i := by
            rcases (Bool.or_eq_true _ _).mp hnb with hp | hn
            · have hSp : isSinglePos cs s (prevPos hm2 i) = true := by simpa [isL] using hp
              have hp_pos := hno_emp (prevPos hm2 i)
              cases hp' : posPal R s (prevPos hm2 i) with
              | nil => simp [posD, hp'] at hp_pos
              | cons y _ =>
                exact ⟨y, hpal_sub_allow _ y (by rw [hp']; simp), fun hyi =>
                  nbr_out_of_single hm3 hsub hclo hpw hSp (prev_ne_self hm3 i) (.inl (fwdDist_prev_next hm2 i).1) (by rw [hp']; simp) hyi⟩
            · have hSn : isSinglePos cs s (nextPos hm2 i) = true := by simpa [isL] using hn
              have hn_pos := hno_emp (nextPos hm2 i)
              cases hn' : posPal R s (nextPos hm2 i) with
              | nil => simp [posD, hn'] at hn_pos
              | cons y _ =>
                exact ⟨y, hpal_sub_allow _ y (by rw [hn']; simp), fun hyi =>
                  nbr_out_of_single hm3 hsub hclo hpw hSn (next_ne_self hm3 i) (.inr (fwdDist_prev_next hm2 i).2) (by rw [hn']; simp) hyi⟩
          obtain ⟨y, hya, hyout⟩ := hex_y
          have hd2 := posD_le_sub_one_of_forb (hpal_sub_allow i) hya hyout
          exact hlarge_d2_ge6 i hns hpos (by omega)
        have hpt : ∀ i : Fin m, (if bdy i then (6 : Int) else 0) ≤ posVal R cs (s, i) := by
          intro i; cases hb : bdy i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hS : isSinglePos cs s i
            · exact hlarge_ge0 i hS (hno_emp i)
            · have := hsing_ge i hS; have hnd := hno_dbl i
              have hne2 : posD R s i ≠ 2 := fun e => by
                have := decide_eq_true (⟨hS, e⟩ : isSinglePos cs s i = true ∧ posD R s i = 2)
                change isDbl i = true at this; rw [hnd] at this; cases this
              simpa [hne2] using this
          · simp only [↓reduceIte]; exact hbdy_ge6 i hb
        have hle := int_sum_map_le (List.finRange m) (fun i => if bdy i then (6 : Int) else 0)
          (fun i => posVal R cs (s, i)) (fun i _ => hpt i)
        have hval : ((List.finRange m).map (fun i => if bdy i then (6 : Int) else 0)).sum =
            (((List.finRange m).filter bdy).length : Int) * 6 :=
          int_sum_ite_const (List.finRange m) bdy 6
        omega
      · -- Exactly 1 large position i0: remaining m-1 singles alternate on even path, so d(i0) <= 1, posVal >= 12!
        have hL_eq1 : ((List.finRange m).filter isL).length = 1 := by omega
        obtain ⟨i0, hi0_eq⟩ : ∃ i0, (List.finRange m).filter isL = [i0] := by
          cases hf : (List.finRange m).filter isL with
          | nil => rw [hf] at hL_eq1; simp at hL_eq1
          | cons i0 r =>
            cases r with
            | nil => exact ⟨i0, rfl⟩
            | cons _ _ => rw [hf] at hL_eq1; simp at hL_eq1
        have hLi0 : isL i0 = true := (List.mem_filter.mp (by rw [hi0_eq]; simp : i0 ∈ (List.finRange m).filter isL)).2
        have hall_other_S : ∀ j : Fin m, j ≠ i0 → isSinglePos cs s j = true := fun j hj =>
          Classical.byContradiction (fun hns => by
            have hns' : isSinglePos cs s j = false := by
              cases h : isSinglePos cs s j
              · rfl
              · exact False.elim (hns h)
            have hmem : j ∈ (List.finRange m).filter isL := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [isL, hns']⟩
            rw [hi0_eq] at hmem; simp at hmem; exact hj hmem)
        have hpick_uv : ∀ j : Fin m, j ≠ i0 → ∃ x, x ∈ posPal R s j ∧ (x = u0 ∨ x = v0) := fun j hj => by
          have hp := hno_emp j
          cases hq : posPal R s j with
          | nil => simp [posD, hq] at hp
          | cons x _ =>
            have hxm : x ∈ posPal R s j := by rw [hq]; simp
            exact ⟨x, by simp, (hsing_iff x).mp (pal_sub_singCol hsub hclo hpw (hall_other_S j hj) hxm)⟩
        obtain ⟨c1, hc1_uv, hc1_next, hc2_prev⟩ := alt_path_endpoints hm3 hodd i0 u0 v0 huv0 (posPal R s) hpick_uv
          (fun j hj _ x hx y hy heq =>
            nbr_out_of_single hm3 hsub hclo hpw (hall_other_S j hj) (next_ne_self hm3 j).symm (.inl (fwdDist_prev_next hm2 j).2) hx (heq ▸ hy))
        have hno_u : u0 ∉ posPal R s i0 := by
          rcases hc1_uv with hcu | hcv
          · rw [← hcu]; exact fun h => nbr_out_of_single hm3 hsub hclo hpw (hall_other_S (nextPos hm2 i0) (next_ne_self hm3 i0)) (next_ne_self hm3 i0) (.inr (fwdDist_prev_next hm2 i0).2) hc1_next h
          · have h2 : (if c1 = u0 then v0 else u0) = u0 := by simp [hcv, huv0.symm]
            rw [h2] at hc2_prev
            exact fun h => nbr_out_of_single hm3 hsub hclo hpw (hall_other_S (prevPos hm2 i0) (prev_ne_self hm3 i0)) (prev_ne_self hm3 i0) (.inl (fwdDist_prev_next hm2 i0).1) hc2_prev h
        have hno_v : v0 ∉ posPal R s i0 := by
          rcases hc1_uv with hcu | hcv
          · have h2 : (if c1 = u0 then v0 else u0) = v0 := by simp [hcu]
            rw [h2] at hc2_prev
            exact fun h => nbr_out_of_single hm3 hsub hclo hpw (hall_other_S (prevPos hm2 i0) (prev_ne_self hm3 i0)) (prev_ne_self hm3 i0) (.inl (fwdDist_prev_next hm2 i0).1) hc2_prev h
          · rw [← hcv]; exact fun h => nbr_out_of_single hm3 hsub hclo hpw (hall_other_S (nextPos hm2 i0) (next_ne_self hm3 i0)) (next_ne_self hm3 i0) (.inr (fwdDist_prev_next hm2 i0).2) hc1_next h
        have huv_allow : u0 ∈ allow ∧ v0 ∈ allow := by
          rcases hc1_uv with hcu | hcv
          · refine ⟨hpal_sub_allow (nextPos hm2 i0) u0 (hcu ▸ hc1_next), hpal_sub_allow (prevPos hm2 i0) v0 ?_⟩
            rw [ite_eq_left hcu] at hc2_prev; exact hc2_prev
          · have hnc : c1 ≠ u0 := fun e => huv0 (e.symm.trans hcv)
            refine ⟨hpal_sub_allow (prevPos hm2 i0) u0 ?_, hpal_sub_allow (nextPos hm2 i0) v0 (hcv ▸ hc1_next)⟩
            rw [ite_eq_right hnc] at hc2_prev; exact hc2_prev
        have hnd3 : ([u0, v0] ++ posPal R s i0).Nodup := List.nodup_append.mpr
          ⟨by simp [huv0], posPal_nodup R s i0, fun x hx y hy heq => by
            subst heq; simp at hx; rcases hx with rfl | rfl; exact hno_u hy; exact hno_v hy⟩
        have hd_le1 : posD R s i0 ≤ 1 := by
          have hle := nodup_len_le_of_subset (ys := allow) hnd3 (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · simp at h1; rcases h1 with rfl | rfl; exact huv_allow.1; exact huv_allow.2
            · exact hpal_sub_allow i0 x h2)
          simp only [List.length_append, List.length_cons, List.length_nil] at hle
          unfold posD; omega
        have hi0_ge12 : 12 ≤ posVal R cs (s, i0) := by
          have hpos := hno_emp i0
          obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (s, i0) hpos
          have hge2 : 2 ≤ (posSet C).length := by
            have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
            by_cases he : (posSet C).length = 1
            · have hst : isSinglePos cs s i0 = true := (isSinglePos_iff hsub hclo hpw s i0).mpr ⟨C, hC, he, hpC⟩
              simp [isL, hst] at hLi0
            · omega
          have hch : charge6 (compSize cs (s, i0)) ≤ 12 := by
            rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_le_12 hge2
          unfold posVal; simp only [show posD R s i0 ≠ 0 by omega, ↓reduceIte]; omega
        have hpt : ∀ i : Fin m, (if i = i0 then (12 : Int) else 0) ≤ posVal R cs (s, i) := by
          intro i; by_cases he : i = i0
          · subst he; simp [hi0_ge12]
          · simp only [he, ↓reduceIte]
            have hS := hall_other_S i he
            have := hsing_ge i hS; have hnd := hno_dbl i
            have hne2 : posD R s i ≠ 2 := fun e => by
              have := decide_eq_true (⟨hS, e⟩ : isSinglePos cs s i = true ∧ posD R s i = 2)
              change isDbl i = true at this; rw [hnd] at this; cases this
            simpa [hne2] using this
        have hle := int_sum_map_le (List.finRange m) (fun i => if i = i0 then (12 : Int) else 0)
          (fun i => posVal R cs (s, i)) (fun i _ => hpt i)
        have hval : ((List.finRange m).map (fun i => if i = i0 then (12 : Int) else 0)).sum = 12 := by
          rw [int_sum_filter_split (List.finRange m) (fun i => decide (i = i0))]
          have hfeq : (List.finRange m).filter (fun i => decide (i = i0)) = [i0] := by
            have hnd := (List.nodup_finRange m).filter (fun i => decide (i = i0))
            have hm' : i0 ∈ (List.finRange m).filter (fun i => decide (i = i0)) := List.mem_filter.mpr ⟨List.mem_finRange i0, decide_eq_true rfl⟩
            cases hf : (List.finRange m).filter (fun i => decide (i = i0)) with
            | nil => rw [hf] at hm'; simp at hm'
            | cons a r =>
              have ha : a = i0 := decide_eq_true_eq.mp (List.mem_filter.mp (by rw [hf]; simp : a ∈ _)).2
              cases r with
              | nil => subst ha; rfl
              | cons b _ =>
                have hb : b = i0 := decide_eq_true_eq.mp (List.mem_filter.mp (by rw [hf]; simp : b ∈ _)).2
                rw [hf] at hnd; simp at hnd; exact False.elim (hnd.1.1 (ha.trans hb.symm))
          rw [hfeq]
          have h0s : (((List.finRange m).filter (fun i => !decide (i = i0))).map (fun i => if i = i0 then (12 : Int) else 0)).sum = 0 := by
            rw [show _ = ((List.finRange m).filter (fun i => !decide (i = i0))).map (fun _ => (0 : Int)) from
              List.map_congr_left (fun i hi => by have := (List.mem_filter.mp hi).2; simp at this; simp [this]), int_sum_map_const]; simp
          simp [h0s]
        omega

/-! ## Case 3: `a = 3, b = 2` (side B >= 24, side A >= -6) -/

private theorem cut_case_32_ok {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1)
    {S R : List (Vtx m)} {cs : List (List (Vtx m))}
    (hRn : R.Nodup) (hSlen : S.length + R.length = 10 * m)
    (hne : ∀ C ∈ cs, C ≠ [])
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hconn : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ C, ReachIn (Hadj m) R u v)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    {c : Nat} (hc_le : c ≤ cs.length)
    (ha3 : (singCol R cs false).length = 3) (hb2 : (singCol R cs true).length = 2) :
    4 * c + 3 ≤ S.length := by
  have hm3 : 3 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hpv := sum_posVal_le_D6 hRn hSlen hne hsub hclo hcov hpw
  have hpalA_le3 : ∀ i : Fin m, posD R false i ≤ 3 := fun i => by have := posD_le_compl_sing hsub hclo false i; simp at this; omega
  have hpalB_le2 : ∀ i : Fin m, posD R true i ≤ 2 := fun i => by have := posD_le_compl_sing hsub hclo true i; simp at this; omega
  have hdisj_AB : ∀ s : Bool, ∀ i : Fin m, ∀ x ∈ posPal R s i, x ∈ singCol R cs s := fun s i x hx => by
    apply Classical.byContradiction; intro hn
    have hnd : (singCol R cs false ++ singCol R cs true).Nodup :=
      List.nodup_append.mpr ⟨singCol_nodup R cs false, singCol_nodup R cs true, fun y hy z hz heq => by
        subst heq; obtain ⟨C, _, _, ⟨s', j⟩, _, hs', hzp⟩ := (mem_singCol_iff R cs true y).mp hz
        cases hs'; exact sing_absent_other hsub hclo hy j hzp⟩
    have hnx : x ∉ singCol R cs (!s) := fun ho => sing_absent_other hsub hclo ho i (by cases s <;> simpa using hx)
    have hnot_app : x ∉ singCol R cs false ++ singCol R cs true := by
      rw [List.mem_append]; intro h
      rcases h with h1 | h2
      · cases s; exact hn h1; exact hnx h1
      · cases s; exact hnx h2; exact hn h2
    have hle := nodup_len_le_of_subset (ys := List.finRange 5)
      (List.nodup_cons.mpr ⟨hnot_app, hnd⟩) (fun _ _ => List.mem_finRange _)
    simp only [List.length_cons, List.length_append, List.length_finRange, ha3, hb2] at hle; omega
  have hno_cross : ∀ C ∈ cs, ∀ p ∈ posSet C, ∀ q ∈ posSet C, p.1 = q.1 := by
    intro C hC p hp q hq
    obtain ⟨x, hx⟩ := (mem_posSet_iff C p).mp hp
    obtain ⟨y, hy⟩ := (mem_posSet_iff C q).mp hq
    have hstep : ∀ a b : Vtx m, ReachIn (Hadj m) R a b → a.1 = b.1 := by
      intro a b hrr; induction hrr with
      | refl _ => rfl
      | @step w z h1 he hz ih =>
        have hw : w ∈ R := by
          cases h1 with
          | refl h => exact h
          | step _ _ h => exact h
        have hcol_disj : ∀ (sw sz : Bool) (iw iz : Fin m) (xw xz : Z5),
            (sw, iw, xw) ∈ R → (sz, iz, xz) ∈ R → xw = xz → sw = sz := by
          intro sw sz iw iz xw xz h1' h2' heq
          have hw' := hdisj_AB sw iw xw ((mem_posPal_iff R sw iw xw).mpr h1')
          have hz' := hdisj_AB sz iz xz ((mem_posPal_iff R sz iz xz).mpr h2')
          cases sw <;> cases sz
          · rfl
          · have h2'' : xw ∈ posPal R true iz := by rw [heq]; exact (mem_posPal_iff R true iz xz).mpr h2'
            exact False.elim (sing_absent_other (s := false) hsub hclo hw' iz h2'')
          · have h1'' : xz ∈ posPal R true iw := by rw [← heq]; exact (mem_posPal_iff R true iw xw).mpr h1'
            exact False.elim (sing_absent_other (s := false) hsub hclo hz' iw h1'')
          · rfl
        rcases he with ⟨hs, _⟩ | ⟨_, hc⟩ | ⟨hs, _⟩ | ⟨hs, _⟩
        · exact ih.trans hs
        · exact ih.trans (hcol_disj w.1 z.1 w.2.1 z.2.1 w.2.2 z.2.2 hw hz hc)
        · exact ih.trans hs
        · exact ih.trans hs
    exact hstep _ _ (hconn C hC _ hx _ hy)
  -- Helper: B palette has 2 colors
  have hBpair : ∃ u v : Z5, u ≠ v ∧ ∀ z, z ∈ singCol R cs true ↔ z = u ∨ z = v := by
    cases h : singCol R cs true with
    | nil => simp [h] at hb2
    | cons u r1 =>
      cases r1 with
      | nil => simp [h] at hb2
      | cons v r2 =>
        cases r2 with
        | nil =>
          have hnd := singCol_nodup R cs true; rw [h] at hnd
          exact ⟨u, v, by simp at hnd; exact hnd, fun z => by simp⟩
        | cons _ _ => simp [h] at hb2
  obtain ⟨uB, vB, huvB, hB_iff⟩ := hBpair
  -- SIDE B >= 24
  have hB_ge24 : 24 ≤ ((List.finRange m).map (fun i => posVal R cs (true, i))).sum := by
    let isEmpB : Fin m → Bool := fun i => decide (posD R true i = 0)
    let isDblB : Fin m → Bool := fun i => decide (isSinglePos cs true i = true ∧ posD R true i = 2)
    let zB := ((List.finRange m).filter isEmpB).length
    have hsingB : ∀ i : Fin m, isSinglePos cs true i = true →
        (if posD R true i = 2 then (-6 : Int) else 0) ≤ posVal R cs (true, i) := by
      intro i hS
      have ⟨hcs1, hpos⟩ := isSinglePos_compSize hsub hclo hpw hS
      have hle2 := hpalB_le2 i
      unfold posVal; simp only [show posD R true i ≠ 0 by omega, ↓reduceIte, hcs1, charge6]; split <;> omega
    have hlargeB : ∀ i : Fin m, isSinglePos cs true i = false → 0 < posD R true i → 6 ≤ posVal R cs (true, i) := by
      intro i hns hpos
      obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (true, i) hpos
      have hge2 : 2 ≤ (posSet C).length := by
        have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
        by_cases he : (posSet C).length = 1
        · have hst : isSinglePos cs true i = true := (isSinglePos_iff hsub hclo hpw true i).mpr ⟨C, hC, he, hpC⟩
          rw [hns] at hst; cases hst
        · omega
      have hch : charge6 (compSize cs (true, i)) ≤ 12 := by
        rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_le_12 hge2
      have hle2 := hpalB_le2 i
      unfold posVal; simp only [show posD R true i ≠ 0 by omega, ↓reduceIte]; omega
    have hdblB_both_emp : ∀ i : Fin m, isDblB i = true → isEmpB (prevPos hm2 i) = true ∧ isEmpB (nextPos hm2 i) = true := by
      intro i hi
      obtain ⟨hS, hd2⟩ := decide_eq_true_eq.mp hi
      have hsub_uv : ∀ x ∈ posPal R true i, x = uB ∨ x = vB := fun x hx => (hB_iff x).mp (hdisj_AB true i x hx)
      have hu : uB ∈ posPal R true i := Classical.byContradiction (fun hn => by
        have := nodup_len_le_of_subset (ys := [vB]) (posPal_nodup R true i)
          (fun x hx => by simp; exact (hsub_uv x hx).resolve_left (fun e => hn (e ▸ hx)))
        simp at this; unfold posD at hd2; omega)
      have hv : vB ∈ posPal R true i := Classical.byContradiction (fun hn => by
        have := nodup_len_le_of_subset (ys := [uB]) (posPal_nodup R true i)
          (fun x hx => by simp; exact (hsub_uv x hx).resolve_right (fun e => hn (e ▸ hx)))
        simp at this; unfold posD at hd2; omega)
      constructor
      · apply decide_eq_true; apply Classical.byContradiction; intro hn
        cases hp' : posPal R true (prevPos hm2 i) with
        | nil => simp [posD, hp'] at hn
        | cons y _ =>
          rcases (hB_iff y).mp (hdisj_AB true _ y (by rw [hp']; simp)) with rfl | rfl
          · exact nbr_out_of_single hm3 hsub hclo hpw hS (prev_ne_self hm3 i).symm (.inr (fwdDist_prev_next hm2 i).1) hu (by rw [hp']; simp)
          · exact nbr_out_of_single hm3 hsub hclo hpw hS (prev_ne_self hm3 i).symm (.inr (fwdDist_prev_next hm2 i).1) hv (by rw [hp']; simp)
      · apply decide_eq_true; apply Classical.byContradiction; intro hn
        cases hp' : posPal R true (nextPos hm2 i) with
        | nil => simp [posD, hp'] at hn
        | cons y _ =>
          rcases (hB_iff y).mp (hdisj_AB true _ y (by rw [hp']; simp)) with rfl | rfl
          · exact nbr_out_of_single hm3 hsub hclo hpw hS (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) hu (by rw [hp']; simp)
          · exact nbr_out_of_single hm3 hsub hclo hpw hS (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) hv (by rw [hp']; simp)
    by_cases hzB1 : 1 ≤ zB
    · have hdbl_le_z : ((List.finRange m).filter isDblB).length ≤ zB := by
        have hle := nodup_len_le_of_subset (ys := ((List.finRange m).filter isEmpB).map (nextPos hm2))
          ((List.nodup_finRange m).filter isDblB) (fun i hi =>
            List.mem_map.mpr ⟨prevPos hm2 i, List.mem_filter.mpr ⟨List.mem_finRange _, (hdblB_both_emp i (List.mem_filter.mp hi).2).1⟩,
              (prev_next_cancel hm2 i).2⟩)
        rw [List.length_map] at hle; exact hle
      have hpt : ∀ i : Fin m, (if isEmpB i then (30 : Int) else if isDblB i then -6 else 0) ≤ posVal R cs (true, i) := by
        intro i; by_cases h0 : posD R true i = 0
        · simp [isEmpB, h0, posVal]
        · simp only [isEmpB, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hS : isSinglePos cs true i
          · simp only [isDblB, hS, Bool.false_eq_true, false_and, decide_false, ↓reduceIte]
            have := hlargeB i hS (by omega); omega
          · have := hsingB i hS
            by_cases hd2 : posD R true i = 2
            · simp only [isDblB, hS, hd2, and_self, decide_true, ↓reduceIte]; simpa [hd2] using this
            · simp only [isDblB, hS, hd2, and_false, decide_false]; simpa [hd2] using this
      have hle := int_sum_map_le (List.finRange m)
        (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0)
        (fun i => posVal R cs (true, i)) (fun i _ => hpt i)
      have hval : ((List.finRange m).map (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0)).sum =
          30 * (zB : Int) - 6 * (((List.finRange m).filter isDblB).length : Int) := by
        rw [int_sum_filter_split (List.finRange m) isEmpB]
        have h30 : (((List.finRange m).filter isEmpB).map (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0)).sum = (zB : Int) * 30 := by
          rw [show ((List.finRange m).filter isEmpB).map (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0) =
              ((List.finRange m).filter isEmpB).map (fun _ => (30 : Int)) from
            List.map_congr_left (fun i hi => by simp [(List.mem_filter.mp hi).2]), int_sum_map_const]
        have hrest := int_sum_filter_split ((List.finRange m).filter (fun i => !isEmpB i)) isDblB
          (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0)
        have hdeq : ((List.finRange m).filter (fun i => !isEmpB i)).filter isDblB = (List.finRange m).filter isDblB := by
          rw [List.filter_filter]; apply List.filter_congr; intro i _
          cases hd : isDblB i; · simp
          · have ⟨_, hd2⟩ := decide_eq_true_eq.mp hd; simp [isEmpB, hd2]
        have hm6 : ((((List.finRange m).filter (fun i => !isEmpB i)).filter isDblB).map
              (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0)).sum =
            (((List.finRange m).filter isDblB).length : Int) * (-6) := by
          rw [hdeq, show ((List.finRange m).filter isDblB).map (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0) =
              ((List.finRange m).filter isDblB).map (fun _ => (-6 : Int)) from
            List.map_congr_left (fun i hi => by
              have ⟨_, hd2⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
              simp [isEmpB, hd2, (List.mem_filter.mp hi).2]), int_sum_map_const]
        have h0s : ((((List.finRange m).filter (fun i => !isEmpB i)).filter (fun i => !isDblB i)).map
              (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0)).sum = 0 := by
          rw [show (((List.finRange m).filter (fun i => !isEmpB i)).filter (fun i => !isDblB i)).map
                (fun i => if isEmpB i then (30 : Int) else if isDblB i then -6 else 0) =
              (((List.finRange m).filter (fun i => !isEmpB i)).filter (fun i => !isDblB i)).map (fun _ => (0 : Int)) from
            List.map_congr_left (fun i hi => by
              have h1 : isEmpB i = false := by simpa using (List.mem_filter.mp (List.mem_filter.mp hi).1).2
              have h2 : isDblB i = false := by simpa using (List.mem_filter.mp hi).2
              rw [h1, h2]; rfl), int_sum_map_const]; simp
        rw [h30, hrest, hm6, h0s]; omega
      omega
    · -- zB = 0: no double singles, some large component C on B has s >= 3 (total >= 30) or s = 2 (total >= 24)
      have hno_empB : ∀ i : Fin m, 0 < posD R true i := fun i => Classical.byContradiction (fun hle => by
        have hmem : i ∈ (List.finRange m).filter isEmpB := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (by omega)⟩
        have := List.length_pos_of_mem hmem; omega)
      have hex_large : ∃ i0 : Fin m, isSinglePos cs true i0 = false := by
        apply Classical.byContradiction; intro hno
        have hallS : ∀ i : Fin m, isSinglePos cs true i = true := fun i =>
          Classical.byContradiction (fun hns => hno ⟨i, by cases h : isSinglePos cs true i <;> simp_all⟩)
        let col : Fin m → Z5 := fun i =>
          Classical.choose (show ∃ x, x ∈ posPal R true i from by
            have hp := hno_empB i; cases h : posPal R true i with
            | nil => simp [posD, h] at hp
            | cons x _ => exact ⟨x, by simp⟩)
        have hcol : ∀ i, col i ∈ posPal R true i := fun i => Classical.choose_spec _
        exact odd_cycle_needs_three_colors hm3 hodd col
          (fun i heq => nbr_out_of_single hm3 hsub hclo hpw (hallS i) (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) (hcol i) (heq ▸ hcol (nextPos hm2 i)))
          ⟨uB, vB, fun i => (hB_iff (col i)).mp (hdisj_AB true i (col i) (hcol i))⟩
      obtain ⟨i0, hi0⟩ := hex_large
      obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (true, i0) (hno_empB i0)
      have hge2 : 2 ≤ (posSet C).length := by
        have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
        by_cases he : (posSet C).length = 1
        · have hst := (isSinglePos_iff hsub hclo hpw true i0).mpr ⟨C, hC, he, hpC⟩
          rw [hi0] at hst; cases hst
        · omega
      have hC_ge24 : 24 ≤ ((posSet C).map (fun p => posVal R cs p)).sum := by
        by_cases hge3 : 3 ≤ (posSet C).length
        · have hle := int_sum_map_le (posSet C) (fun _ => (10 : Int)) (fun p => posVal R cs p)
            (fun p hp => by
              have hps : p.1 = true := hno_cross C hC p hp (true, i0) hpC
              have hpos := comp_pos_occ hsub hC hp
              have hch : charge6 (compSize cs p) = 8 := by
                rw [compSize_eq hsub hclo hpw hC hp]; exact charge6_eq_8 hge3
              unfold posVal; simp only [show posD R p.1 p.2 ≠ 0 by omega, ↓reduceIte, hch]
              have hd := hpalB_le2 p.2; rw [← hps] at hd; omega)
          rw [int_sum_map_const] at hle; omega
        · have hs2 : (posSet C).length = 2 := by omega
          have hle := int_sum_map_le (posSet C) (fun _ => (12 : Int)) (fun p => posVal R cs p)
            (fun p hp => by
              have hps : p.1 = true := hno_cross C hC p hp (true, i0) hpC
              have hpos := comp_pos_occ hsub hC hp
              have hch : charge6 (compSize cs p) = 12 := by
                rw [compSize_eq hsub hclo hpw hC hp, hs2]; decide
              have hex_out : (true, prevPos hm2 p.2) ∉ posSet C ∨ (true, nextPos hm2 p.2) ∉ posSet C := by
                by_cases hp1 : (true, prevPos hm2 p.2) ∈ posSet C
                · right; intro hn1
                  have hpeq : p = (true, p.2) := Prod.ext hps rfl
                  have hnd3 : ([(true, p.2), (true, prevPos hm2 p.2), (true, nextPos hm2 p.2)] : List (Bool × Fin m)).Nodup := by
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
                    exact ⟨⟨fun e => prev_ne_self hm3 p.2 (congrArg Prod.snd e).symm,
                            fun e => next_ne_self hm3 p.2 (congrArg Prod.snd e).symm⟩,
                           fun e => prev_ne_next hm3 p.2 (congrArg Prod.snd e), by simp⟩
                  have hle' := nodup_len_le_of_subset (ys := posSet C) hnd3 (fun w hw => by
                    simp at hw; rcases hw with rfl | rfl | rfl; exact hpeq ▸ hp; exact hp1; exact hn1)
                  simp at hle'; omega
                · exact Or.inl hp1
              have hforb_y : ∃ y : Z5, (y = uB ∨ y = vB) ∧ y ∉ posPal R true p.2 := by
                have hpeq : (true, p.2) ∈ posSet C := (Prod.ext hps rfl : p = (true, p.2)) ▸ hp
                rcases hex_out with hp_out | hn_out
                · cases hp' : posPal R true (prevPos hm2 p.2) with
                  | nil => have := hno_empB (prevPos hm2 p.2); simp [posD, hp'] at this
                  | cons y _ =>
                    have hym : y ∈ posPal R true (prevPos hm2 p.2) := by rw [hp']; simp
                    exact ⟨y, (hB_iff y).mp (hdisj_AB true _ y hym), fun hyi => by
                      have h1 : (true, p.2, y) ∈ C := pos_all_in_comp hsub hclo hC hpeq hyi
                      have h2 : (true, prevPos hm2 p.2, y) ∈ C := hclo C hC _ h1 _ ((mem_posPal_iff R true _ y).mp hym)
                        (Or.inr (Or.inr (Or.inl ⟨rfl, .inr (fwdDist_prev_next hm2 p.2).1, rfl⟩)))
                      exact hp_out ((mem_posSet_iff C _).mpr ⟨y, h2⟩)⟩
                · cases hn' : posPal R true (nextPos hm2 p.2) with
                  | nil => have := hno_empB (nextPos hm2 p.2); simp [posD, hn'] at this
                  | cons y _ =>
                    have hym : y ∈ posPal R true (nextPos hm2 p.2) := by rw [hn']; simp
                    exact ⟨y, (hB_iff y).mp (hdisj_AB true _ y hym), fun hyi => by
                      have h1 : (true, p.2, y) ∈ C := pos_all_in_comp hsub hclo hC hpeq hyi
                      have h2 : (true, nextPos hm2 p.2, y) ∈ C := hclo C hC _ h1 _ ((mem_posPal_iff R true _ y).mp hym)
                        (Or.inr (Or.inr (Or.inl ⟨rfl, .inl (fwdDist_prev_next hm2 p.2).2, rfl⟩)))
                      exact hn_out ((mem_posSet_iff C _).mpr ⟨y, h2⟩)⟩
              obtain ⟨y, hyv, hyout⟩ := hforb_y
              have hd1 : posD R true p.2 ≤ 1 := by
                rcases hyv with rfl | rfl
                · have := nodup_len_le_of_subset (ys := [vB]) (posPal_nodup R true p.2)
                    (fun z hz => by simp; exact ((hB_iff z).mp (hdisj_AB true p.2 z hz)).resolve_left (fun e => hyout (e ▸ hz)))
                  simpa [posD] using this
                · have := nodup_len_le_of_subset (ys := [uB]) (posPal_nodup R true p.2)
                    (fun z hz => by simp; exact ((hB_iff z).mp (hdisj_AB true p.2 z hz)).resolve_right (fun e => hyout (e ▸ hz)))
                  simpa [posD] using this
              unfold posVal; simp only [show posD R p.1 p.2 ≠ 0 by omega, ↓reduceIte, hch]
              rw [hps]; omega)
          rw [int_sum_map_const] at hle; omega
      let inC : Fin m → Bool := fun i => decide ((true, i) ∈ posSet C)
      have hsplit := int_sum_filter_split (List.finRange m) inC (fun i => posVal R cs (true, i))
      have hperm : (((List.finRange m).filter inC).map (fun i => posVal R cs (true, i))).sum =
          ((posSet C).map (fun p => posVal R cs p)).sum := by
        have hmap_eq : (posSet C).map (fun p => posVal R cs p) =
            ((posSet C).map Prod.snd).map (fun i => posVal R cs (true, i)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p hp
          have hps := hno_cross C hC p hp (true, i0) hpC
          have : p = (true, p.2) := Prod.ext hps rfl
          simp [← this]
        rw [hmap_eq]
        have hnd2 : ((posSet C).map Prod.snd).Nodup := by
          have haux : ∀ ps : List (Bool × Fin m), ps.Nodup → (∀ p ∈ ps, p.1 = true) → (ps.map Prod.snd).Nodup := by
            intro ps; induction ps with
            | nil => intro _ _; exact .nil
            | cons p rest ih =>
              intro hn hall; rw [List.nodup_cons] at hn
              refine List.nodup_cons.mpr ⟨?_, ih hn.2 (fun q hq => hall q (by simp [hq]))⟩
              intro hm'; rcases List.mem_map.mp hm' with ⟨q, hq, hqe⟩
              exact hn.1 ((Prod.ext ((hall q (by simp [hq])).trans (hall p (by simp)).symm) hqe) ▸ hq)
          exact haux (posSet C) (posSet_nodup C) (fun p hp => hno_cross C hC p hp (true, i0) hpC)
        exact int_sum_perm_eq (fun i => posVal R cs (true, i)) ((List.nodup_finRange m).filter inC) hnd2 (fun i => by
          simp only [List.mem_filter, List.mem_finRange, true_and, inC, decide_eq_true_eq, List.mem_map]
          constructor
          · intro hi; exact ⟨(true, i), hi, rfl⟩
          · rintro ⟨p, hp, rfl⟩
            have hps := hno_cross C hC p hp (true, i0) hpC
            exact (Prod.ext hps rfl : p = (true, p.2)) ▸ hp)
      have hrest_nonneg : 0 ≤ (((List.finRange m).filter (fun i => !inC i)).map (fun i => posVal R cs (true, i))).sum := by
        have hle := int_sum_map_le ((List.finRange m).filter (fun i => !inC i)) (fun _ => (0 : Int))
          (fun i => posVal R cs (true, i)) (fun i _ => by
            cases hS : isSinglePos cs true i
            · have := hlargeB i hS (hno_empB i); omega
            · have := hsingB i hS
              have hne2 : posD R true i ≠ 2 := fun e => by
                have hdbl := decide_eq_true (⟨hS, e⟩ : isSinglePos cs true i = true ∧ posD R true i = 2)
                have h0 := decide_eq_true_eq.mp (hdblB_both_emp i hdbl).1
                have := hno_empB (prevPos hm2 i); omega
              simpa [hne2] using this)
        rw [int_sum_map_const] at hle; simpa using hle
      rw [hsplit, hperm]; omega
  -- SIDE A >= -6 (charging argument with at most 1 exceptional double single)
  have hA_ge_m6 : (-6 : Int) ≤ ((List.finRange m).map (fun i => posVal R cs (false, i))).sum := by
    let isEmpA : Fin m → Bool := fun i => decide (posD R false i = 0)
    let isS3 : Fin m → Bool := fun i => decide (isSinglePos cs false i = true ∧ posD R false i = 3)
    let isS2 : Fin m → Bool := fun i => decide (isSinglePos cs false i = true ∧ posD R false i = 2)
    let isExc : Fin m → Bool := fun i => isS2 i && !isEmpA (prevPos hm2 i) && !isEmpA (nextPos hm2 i)
    -- Every S3 has both neighbours empty
    have hS3_emp : ∀ i : Fin m, isS3 i = true → isEmpA (prevPos hm2 i) = true ∧ isEmpA (nextPos hm2 i) = true := by
      intro i hi
      obtain ⟨hS, hd3⟩ := decide_eq_true_eq.mp hi
      have hfull : ∀ x ∈ singCol R cs false, x ∈ posPal R false i := fun x hx =>
        Classical.byContradiction (fun hn => by
          have := posD_le_sub_one_of_forb (fun y hy => hdisj_AB false i y hy) hx hn
          omega)
      constructor
      · apply decide_eq_true; apply Classical.byContradiction; intro hn
        cases hp' : posPal R false (prevPos hm2 i) with
        | nil => simp [posD, hp'] at hn
        | cons y _ =>
          have hym : y ∈ posPal R false (prevPos hm2 i) := by rw [hp']; simp
          exact nbr_out_of_single hm3 hsub hclo hpw hS (prev_ne_self hm3 i).symm (.inr (fwdDist_prev_next hm2 i).1)
            (hfull y (hdisj_AB false _ y hym)) hym
      · apply decide_eq_true; apply Classical.byContradiction; intro hn
        cases hp' : posPal R false (nextPos hm2 i) with
        | nil => simp [posD, hp'] at hn
        | cons y _ =>
          have hym : y ∈ posPal R false (nextPos hm2 i) := by rw [hp']; simp
          exact nbr_out_of_single hm3 hsub hclo hpw hS (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2)
            (hfull y (hdisj_AB false _ y hym)) hym
    -- Unpack the 3 colors of side A
    have hAtriple : ∃ a1 a2 a3 : Z5, a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧ ∀ z, z ∈ singCol R cs false ↔ z = a1 ∨ z = a2 ∨ z = a3 := by
      cases h : singCol R cs false with
      | nil => simp [h] at ha3
      | cons a1 r1 =>
        cases r1 with
        | nil => simp [h] at ha3
        | cons a2 r2 =>
          cases r2 with
          | nil => simp [h] at ha3
          | cons a3 r3 =>
            cases r3 with
            | nil =>
              have hnd := singCol_nodup R cs false; rw [h] at hnd
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
              exact ⟨a1, a2, a3, hnd.1.1, hnd.1.2, hnd.2.1, fun z => by simp⟩
            | cons _ _ => simp [h] at ha3
    obtain ⟨a1, a2, a3, ha12, ha13, ha23, hA_iff⟩ := hAtriple
    -- At most 1 exceptional double single on A
    have hexc_pair : ∀ i : Fin m, isExc i = true → ∃ p q : Z5, p ≠ q ∧ p ∈ posPal R false i ∧ q ∈ posPal R false i ∧
        (q = p + 2 ∨ p = q + 2) ∧ (p ∈ singCol R cs false ∧ q ∈ singCol R cs false) := by
      intro i hi
      obtain ⟨⟨h2i, hnp⟩, hnn⟩ := by
        simp only [isExc, Bool.and_eq_true, Bool.not_eq_true'] at hi; exact hi
      obtain ⟨hS, hd2⟩ := decide_eq_true_eq.mp h2i
      obtain ⟨C, hC, h1C, hpC⟩ := (isSinglePos_iff hsub hclo hpw false i).mp hS
      obtain ⟨p, q, hpq, hpq_iff⟩ := pal_eq_two_pair hd2
      have hp_in : p ∈ posPal R false i := (hpq_iff p).mpr (.inl rfl)
      have hq_in : q ∈ posPal R false i := (hpq_iff q).mpr (.inr rfl)
      have hpA := hdisj_AB false i p hp_in
      have hqA := hdisj_AB false i q hq_in
      have hp_pos : 0 < posD R false (prevPos hm2 i) := by have := of_decide_eq_false hnp; omega
      have hn_pos : 0 < posD R false (nextPos hm2 i) := by have := of_decide_eq_false hnn; omega
      have hr_ex : ∃ r : Z5, r ∈ posPal R false (prevPos hm2 i) ∧ r ≠ p ∧ r ≠ q := by
        cases h1 : posPal R false (prevPos hm2 i) with
        | nil => simp [posD, h1] at hp_pos
        | cons r _ =>
          refine ⟨r, by simp,
            fun e => nbr_out_of_single hm3 hsub hclo hpw hS (prev_ne_self hm3 i).symm (.inr (fwdDist_prev_next hm2 i).1) hp_in (e ▸ by rw [h1]; simp),
            fun e => nbr_out_of_single hm3 hsub hclo hpw hS (prev_ne_self hm3 i).symm (.inr (fwdDist_prev_next hm2 i).1) hq_in (e ▸ by rw [h1]; simp)⟩
      obtain ⟨r, hrP, hrp, hrq⟩ := hr_ex
      have hrA := hdisj_AB false _ r hrP
      have hrN : r ∈ posPal R false (nextPos hm2 i) := by
        cases h1 : posPal R false (nextPos hm2 i) with
        | nil => simp [posD, h1] at hn_pos
        | cons y _ =>
          have hym : y ∈ posPal R false (nextPos hm2 i) := by rw [h1]; simp
          have hyp : y ≠ p := fun e => nbr_out_of_single hm3 hsub hclo hpw hS (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) hp_in (e ▸ hym)
          have hyq : y ≠ q := fun e => nbr_out_of_single hm3 hsub hclo hpw hS (next_ne_self hm3 i).symm (.inl (fwdDist_prev_next hm2 i).2) hq_in (e ▸ hym)
          have hyA := hdisj_AB false _ y hym
          have hyr : y = r := mem_three_uniq ((hA_iff p).mp hpA) ((hA_iff q).mp hqA) ((hA_iff r).mp hrA) ((hA_iff y).mp hyA) hpq hrp hrq hyp hyq
          have hyr' : r = y := hyr.symm
          rw [h1] at hym; rw [hyr']; exact hym
      have hforb_prev : ∀ z ∈ posPal R false i, z ≠ r + 2 := fun z hz e => by
        have hC1 := pos_all_in_comp hsub hclo hC hpC hz
        have hC2 := hclo C hC _ hC1 _ ((mem_posPal_iff R false _ r).mp hrP)
          (Or.inr (Or.inr (Or.inr ⟨rfl, (prev_ne_self hm3 i).symm, Or.inr ⟨by simp [(fwdDist_prev_next hm2 i).1], e⟩⟩)))
        have hle := nodup_len_le_of_subset (ys := posSet C)
          (by simp [show (false, i) ≠ (false, prevPos hm2 i) from fun q' => prev_ne_self hm3 i (congrArg Prod.snd q').symm] : ([(false, i), (false, prevPos hm2 i)]).Nodup)
          (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpC; exact (mem_posSet_iff C _).mpr ⟨r, hC2⟩)
        simp at hle; omega
      have hforb_next : ∀ z ∈ posPal R false i, r ≠ z + 2 := fun z hz e => by
        have hC1 := pos_all_in_comp hsub hclo hC hpC hz
        have hC2 := hclo C hC _ hC1 _ ((mem_posPal_iff R false _ r).mp hrN)
          (Or.inr (Or.inr (Or.inr ⟨rfl, (next_ne_self hm3 i).symm, Or.inl ⟨by simp [(fwdDist_prev_next hm2 i).2], e⟩⟩)))
        have hle := nodup_len_le_of_subset (ys := posSet C)
          (by simp [show (false, i) ≠ (false, nextPos hm2 i) from fun q' => next_ne_self hm3 i (congrArg Prod.snd q').symm] : ([(false, i), (false, nextPos hm2 i)]).Nodup)
          (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpC; exact (mem_posSet_iff C _).mpr ⟨r, hC2⟩)
        simp at hle; omega
      have hconstr := z5_pair_in_three_except p q r hpq hrp.symm hrq.symm (fun hbad => by
        rcases hbad with (h | h) | (h | h)
        · exact hforb_prev p hp_in h
        · exact hforb_next p hp_in h
        · exact hforb_prev q hq_in h
        · exact hforb_next q hq_in h)
      exact ⟨p, q, hpq, hp_in, hq_in, hconstr, hpA, hqA⟩
    have hexc_le1 : ((List.finRange m).filter isExc).length ≤ 1 := by
      -- Since {a1, a2, a3} has size 3, by z5_constrained_of_three there is at least one constrained pair;
      -- wait: two exceptional singles could only exist if they have DIFFERENT constrained pairs,
      -- which forces a third color c to have a constrained pair with both, impossible by z5_constr_pair_unique!
      cases hf : (List.finRange m).filter isExc with
      | nil => simp
      | cons i1 r1 =>
        cases r1 with
        | nil => simp
        | cons i2 _ =>
          have h1 : isExc i1 = true := (List.mem_filter.mp (by rw [hf]; simp : i1 ∈ _)).2
          have h2 : isExc i2 = true := (List.mem_filter.mp (by rw [hf]; simp : i2 ∈ _)).2
          have hnd := (List.nodup_finRange m).filter isExc; rw [hf] at hnd
          have hne12 : i1 ≠ i2 := by simp at hnd; exact hnd.1.1
          have hS1 := (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1).1
          have hS2 := (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h2).1).1).1
          obtain ⟨p1, q1, hpq1, hp1, hq1, hc1, hp1A, hq1A⟩ := hexc_pair i1 h1
          obtain ⟨p2, q2, hpq2, hp2, hq2, hc2, hp2A, hq2A⟩ := hexc_pair i2 h2
          -- Actually, in ANY 3-element subset {a1, a2, a3} of Z/5, the constrained pair is unique?
          -- WAIT! Check {0, 1, 3} -> {1, 3} (1 pair). Check {0, 2, 4} -> {0, 2} AND {2, 4} (2 pairs)!
          -- AHA! For i1 to be exceptional, the THIRD color r1 is unconstrained with BOTH p1 and q1!
          -- So if {a1, a2, a3} = {0, 2, 4}, r1 = 0 has (0,2) constrained, r1 = 2 has both, r1 = 4 has (2,4)!
          -- So NO exceptional single exists for {0, 2, 4} at all, and for {p1, q1, r1} where r1 is unconstrained
          -- with p1 and q1, z5_constr_pair_unique proves {p1, q1} is the UNIQUE constrained pair in {p1, q1, r1}!
          -- Let's re-extract r1 directly from h1 (actually add `r1` unconstrained to `hexc_pair`!).
          have hsame : (p2 = p1 ∧ q2 = q1) ∨ (p2 = q1 ∧ q2 = p1) := by
            apply Classical.byContradiction; intro hdiff
            have hr1_ex : ∃ r : Z5, r ∈ posPal R false (prevPos hm2 i1) ∧ r ≠ p1 ∧ r ≠ q1 ∧
                ¬(r = p1 + 2 ∨ p1 = r + 2) ∧ ¬(r = q1 + 2 ∨ q1 = r + 2) := by
              obtain ⟨⟨h2i, hnp⟩, hnn⟩ := by simp only [isExc, Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1
              obtain ⟨C, hC, _, hpC⟩ := (isSinglePos_iff hsub hclo hpw false i1).mp hS1
              have hp_pos : 0 < posD R false (prevPos hm2 i1) := by have := of_decide_eq_false hnp; omega
              have hn_pos : 0 < posD R false (nextPos hm2 i1) := by have := of_decide_eq_false hnn; omega
              cases hl : posPal R false (prevPos hm2 i1) with
              | nil => simp [posD, hl] at hp_pos
              | cons r _ =>
                have hrp : r ≠ p1 := fun e => nbr_out_of_single hm3 hsub hclo hpw hS1 (prev_ne_self hm3 i1).symm (.inr (fwdDist_prev_next hm2 i1).1) hp1 (e ▸ by rw [hl]; simp)
                have hrq : r ≠ q1 := fun e => nbr_out_of_single hm3 hsub hclo hpw hS1 (prev_ne_self hm3 i1).symm (.inr (fwdDist_prev_next hm2 i1).1) hq1 (e ▸ by rw [hl]; simp)
                have hrA := hdisj_AB false _ r (by rw [hl]; simp)
                have hrN : r ∈ posPal R false (nextPos hm2 i1) := by
                  cases hl' : posPal R false (nextPos hm2 i1) with
                  | nil => simp [posD, hl'] at hn_pos
                  | cons y _ =>
                    have hym : y ∈ posPal R false (nextPos hm2 i1) := by rw [hl']; simp
                    have hyp : y ≠ p1 := fun e => nbr_out_of_single hm3 hsub hclo hpw hS1 (next_ne_self hm3 i1).symm (.inl (fwdDist_prev_next hm2 i1).2) hp1 (e ▸ hym)
                    have hyq : y ≠ q1 := fun e => nbr_out_of_single hm3 hsub hclo hpw hS1 (next_ne_self hm3 i1).symm (.inl (fwdDist_prev_next hm2 i1).2) hq1 (e ▸ hym)
                    have hyA := hdisj_AB false _ y hym
                    have hyr : y = r := mem_three_uniq ((hA_iff p1).mp hp1A) ((hA_iff q1).mp hq1A) ((hA_iff r).mp hrA) ((hA_iff y).mp hyA) hpq1 hrp hrq hyp hyq
                    have hyr' : r = y := hyr.symm
                    rw [hl'] at hym; rw [hyr']; exact hym
                have hrl : r ∈ posPal R false (prevPos hm2 i1) := by rw [hl]; simp
                have hfp : ∀ z ∈ posPal R false i1, z ≠ r + 2 := fun z hz e => by
                  have hC1 := pos_all_in_comp hsub hclo hC hpC hz
                  have hC2 := hclo C hC _ hC1 _ ((mem_posPal_iff R false _ r).mp hrl)
                    (Or.inr (Or.inr (Or.inr ⟨rfl, (prev_ne_self hm3 i1).symm, Or.inr ⟨by simp [(fwdDist_prev_next hm2 i1).1], e⟩⟩)))
                  have hle := nodup_len_le_of_subset (ys := posSet C)
                    (by simp [show (false, i1) ≠ (false, prevPos hm2 i1) from fun q' => prev_ne_self hm3 i1 (congrArg Prod.snd q').symm] : ([(false, i1), (false, prevPos hm2 i1)]).Nodup)
                    (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpC; exact (mem_posSet_iff C _).mpr ⟨r, hC2⟩)
                  simp at hle; omega
                have hfn : ∀ z ∈ posPal R false i1, r ≠ z + 2 := fun z hz e => by
                  have hC1 := pos_all_in_comp hsub hclo hC hpC hz
                  have hC2 := hclo C hC _ hC1 _ ((mem_posPal_iff R false _ r).mp hrN)
                    (Or.inr (Or.inr (Or.inr ⟨rfl, (next_ne_self hm3 i1).symm, Or.inl ⟨by simp [(fwdDist_prev_next hm2 i1).2], e⟩⟩)))
                  have hle := nodup_len_le_of_subset (ys := posSet C)
                    (by simp [show (false, i1) ≠ (false, nextPos hm2 i1) from fun q' => next_ne_self hm3 i1 (congrArg Prod.snd q').symm] : ([(false, i1), (false, nextPos hm2 i1)]).Nodup)
                    (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hpC; exact (mem_posSet_iff C _).mpr ⟨r, hC2⟩)
                  simp at hle; omega
                rw [hl] at hrl
                exact ⟨r, hrl, hrp, hrq, fun h => h.elim (hfn p1 hp1) (hfp p1 hp1), fun h => h.elim (hfn q1 hq1) (hfp q1 hq1)⟩
            obtain ⟨r, hrP, hrp, hrq, hrc1, hrc2⟩ := hr1_ex
            have hrA := hdisj_AB false _ r hrP
            have hmem3 : ∀ x ∈ singCol R cs false, x = p1 ∨ x = q1 ∨ x = r := fun x hx =>
              mem_three_cover ((hA_iff p1).mp hp1A) ((hA_iff q1).mp hq1A) ((hA_iff r).mp hrA) ((hA_iff x).mp hx) hpq1 hrp hrq
            rcases hc2 with he | he
            · have := z5_constr_pair_unique p1 q1 r p2 hpq1 hrp.symm hrq.symm hrc1 hrc2
                (hmem3 p2 hp2A) (he ▸ hmem3 q2 hq2A)
              rcases this with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · exact hdiff (.inl ⟨hA, by rw [he, hB]⟩)
              · exact hdiff (.inr ⟨hA, by rw [he, hB]⟩)
            · have := z5_constr_pair_unique p1 q1 r q2 hpq1 hrp.symm hrq.symm hrc1 hrc2
                (hmem3 q2 hq2A) (he ▸ hmem3 p2 hp2A)
              rcases this with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · exact hdiff (.inr ⟨by rw [he, hB], hA⟩)
              · exact hdiff (.inl ⟨by rw [he, hB], hA⟩)
          rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc1 with rfl | rfl
          · exact False.elim (hne12 (double_same_constr_unique hodd hsub hclo hpw hS1 hS2 ⟨hp1, hq1⟩ ⟨hp2, hq2⟩))
          · exact False.elim (hne12 (double_same_constr_unique hodd hsub hclo hpw hS1 hS2 ⟨hq1, hp1⟩ ⟨hq2, hp2⟩))
          · exact False.elim (hne12 (double_same_constr_unique hodd hsub hclo hpw hS1 hS2 ⟨hp1, hq1⟩ ⟨hq2, hp2⟩))
          · exact False.elim (hne12 (double_same_constr_unique hodd hsub hclo hpw hS1 hS2 ⟨hq1, hp1⟩ ⟨hp2, hq2⟩))
    -- Charging inequality on A: sum posVal(false, i) >= 30*zA - 12*|S3| - 6*|S2| >= 18*zA - 6 >= -6
    let chgL : Fin m → Int := fun i => if isEmpA (prevPos hm2 i) && (isS3 i || isS2 i) then 6 else 0
    let chgR : Fin m → Int := fun i => if isEmpA (nextPos hm2 i) && (isS3 i || isS2 i) then 6 else 0
    have hsum_perm_next : ∀ f : Fin m → Int, ((List.finRange m).map (fun i => f (nextPos hm2 i))).sum = ((List.finRange m).map f).sum := by
      intro f
      have hnd := nodup_map_inj (List.nodup_finRange m) (fun _ _ h => nextPos_inj hm2 h)
      have := int_sum_perm_eq f hnd (List.nodup_finRange m) (fun i => by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨prevPos hm2 i, (prev_next_cancel hm2 i).2⟩)
      simpa [List.map_map, Function.comp_def] using this
    have hsum_perm_prev : ∀ f : Fin m → Int, ((List.finRange m).map (fun i => f (prevPos hm2 i))).sum = ((List.finRange m).map f).sum := by
      intro f
      have hnd := nodup_map_inj (List.nodup_finRange m) (fun _ _ h => prevPos_inj hm2 h)
      have := int_sum_perm_eq f hnd (List.nodup_finRange m) (fun i => by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨nextPos hm2 i, (prev_next_cancel hm2 i).1⟩)
      simpa [List.map_map, Function.comp_def] using this
    have hchg_ub : ((List.finRange m).map chgL).sum + ((List.finRange m).map chgR).sum ≤
        12 * (((List.finRange m).filter isEmpA).length : Int) := by
      have hL := hsum_perm_prev (fun e => if isEmpA e && (isS3 (nextPos hm2 e) || isS2 (nextPos hm2 e)) then (6 : Int) else 0)
      have hL' : ((List.finRange m).map chgL).sum =
          ((List.finRange m).map (fun e => if isEmpA e && (isS3 (nextPos hm2 e) || isS2 (nextPos hm2 e)) then (6 : Int) else 0)).sum := by
        rw [← hL]; apply congrArg List.sum; apply List.map_congr_left; intro i _
        simp [chgL, (prev_next_cancel hm2 i).2]
      have hR := hsum_perm_next (fun e => if isEmpA e && (isS3 (prevPos hm2 e) || isS2 (prevPos hm2 e)) then (6 : Int) else 0)
      have hR' : ((List.finRange m).map chgR).sum =
          ((List.finRange m).map (fun e => if isEmpA e && (isS3 (prevPos hm2 e) || isS2 (prevPos hm2 e)) then (6 : Int) else 0)).sum := by
        rw [← hR]; apply congrArg List.sum; apply List.map_congr_left; intro i _
        simp [chgR, (prev_next_cancel hm2 i).1]
      have h1 := int_sum_map_le (List.finRange m)
        (fun e => if isEmpA e && (isS3 (nextPos hm2 e) || isS2 (nextPos hm2 e)) then (6 : Int) else 0)
        (fun e => if isEmpA e then (6 : Int) else 0) (fun e _ => by cases isEmpA e <;> simp; split <;> omega)
      have h2 := int_sum_map_le (List.finRange m)
        (fun e => if isEmpA e && (isS3 (prevPos hm2 e) || isS2 (prevPos hm2 e)) then (6 : Int) else 0)
        (fun e => if isEmpA e then (6 : Int) else 0) (fun e _ => by cases isEmpA e <;> simp; split <;> omega)
      have he : ((List.finRange m).map (fun e => if isEmpA e then (6 : Int) else 0)).sum =
          (((List.finRange m).filter isEmpA).length : Int) * 6 :=
        int_sum_ite_const (List.finRange m) isEmpA 6
      omega
    have hpt_lb : ∀ i : Fin m,
        (if isEmpA i then (30 : Int) else 0) - (if isExc i then 6 else 0) - (chgL i + chgR i) ≤
        posVal R cs (false, i) := by
      intro i; unfold posVal
      by_cases h0 : posD R false i = 0
      · simp [isEmpA, h0, isExc, isS2, isS3, chgL, chgR]
      · simp only [isEmpA, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < posD R false i := by omega
        obtain ⟨C, hC, hpC⟩ := occ_has_comp hcov (false, i) hpos
        by_cases h1 : (posSet C).length = 1
        · have hS : isSinglePos cs false i = true := (isSinglePos_iff hsub hclo hpw false i).mpr ⟨C, hC, h1, hpC⟩
          have hcs1 : compSize cs (false, i) = 1 := by rw [compSize_eq hsub hclo hpw hC hpC, h1]
          rw [hcs1]; unfold charge6; simp only [↓reduceIte]
          have hd3 := hpalA_le3 i
          by_cases h3 : posD R false i = 3
          · have hs3 : isS3 i = true := decide_eq_true ⟨hS, h3⟩
            have ⟨hep, hen⟩ := hS3_emp i hs3
            have hs2 : isS2 i = false := by simp [isS2, h3]
            simp [chgL, chgR, hs3, hs2, hep, hen, isExc, h3]
          · by_cases h2 : posD R false i = 2
            · have hs2 : isS2 i = true := decide_eq_true ⟨hS, h2⟩
              have hs3 : isS3 i = false := by simp [isS3, h2]
              cases hep : isEmpA (prevPos hm2 i) <;> cases hen : isEmpA (nextPos hm2 i) <;>
                simp [chgL, chgR, hs3, hs2, hep, hen, isExc, h2]
            · have hs3 : isS3 i = false := by simp [isS3, h3]
              have hs2 : isS2 i = false := by simp [isS2, h2]
              simp [chgL, chgR, hs3, hs2, isExc]; omega
        · have hge1 : 1 ≤ (posSet C).length := List.length_pos_of_mem hpC
          have hch : charge6 (compSize cs (false, i)) ≤ 12 := by
            rw [compSize_eq hsub hclo hpw hC hpC]; exact charge6_le_12 (by omega)
          have hns : isSinglePos cs false i = false := by
            cases h : isSinglePos cs false i; · rfl
            · obtain ⟨D, hD, h1D, hpD⟩ := (isSinglePos_iff hsub hclo hpw false i).mp h
              have := pos_uniq_comp hsub hclo hpw hD hC hpD hpC; subst this; exact False.elim (h1 h1D)
          have hd3 := hpalA_le3 i
          simp [isExc, isS2, isS3, chgL, chgR, hns]; omega
    have hsum_lb := int_sum_map_le (List.finRange m)
      (fun i => (if isEmpA i then (30 : Int) else 0) - (if isExc i then 6 else 0) - (chgL i + chgR i))
      (fun i => posVal R cs (false, i)) (fun i _ => hpt_lb i)
    rw [int_sum_map_sub, int_sum_map_sub] at hsum_lb
    have hsum_add : ((List.finRange m).map (fun i => chgL i + chgR i)).sum =
        ((List.finRange m).map chgL).sum + ((List.finRange m).map chgR).sum := by
      have : ∀ xs : List (Fin m), (xs.map (fun i => chgL i + chgR i)).sum = (xs.map chgL).sum + (xs.map chgR).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a r ih => simp [ih]; omega
      exact this _
    have h30 : ((List.finRange m).map (fun i => if isEmpA i then (30 : Int) else 0)).sum =
        (((List.finRange m).filter isEmpA).length : Int) * 30 :=
      int_sum_ite_const (List.finRange m) isEmpA 30
    have h6 : ((List.finRange m).map (fun i => if isExc i then (6 : Int) else 0)).sum =
        (((List.finRange m).filter isExc).length : Int) * 6 :=
      int_sum_ite_const (List.finRange m) isExc 6
    omega
  rw [allPos_sum_split] at hpv
  have hc_int : (c : Int) ≤ (cs.length : Int) := by exact_mod_cast hc_le
  omega

/-! ## Main theorem `H_cut_lower_bound` with `flipV` symmetry reduction -/

private theorem H_cut_lower_bound_wlog {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1)
    (S : List (Vtx m)) (hSn : S.Nodup) (c : Nat) (hc2 : 2 ≤ c)
    (ha : AtLeastG (Hadj m) S c)
    (hge : (singCol ((allVtx m).filter (fun v => decide (v ∉ S)))
              (allComps (HadjBool m) ((allVtx m).filter (fun v => decide (v ∉ S)))) true).length ≤
           (singCol ((allVtx m).filter (fun v => decide (v ∉ S)))
              (allComps (HadjBool m) ((allVtx m).filter (fun v => decide (v ∉ S)))) false).length) :
    4 * c + 3 ≤ S.length := by
  let R := (allVtx m).filter (fun v => decide (v ∉ S))
  have hRn : R.Nodup := (allVtx_nodup m).filter _
  have hnotS : ∀ v, v ∉ S ↔ v ∈ R := fun v => by simp [R, mem_allVtx]
  let cs := allComps (HadjBool m) R
  have hc_le : c ≤ cs.length := atLeast_le_comps_exact (simple_H m) hRn (HadjBool_iff m) hnotS ha
  obtain ⟨hne, _, hsub, hconn, hclo, hcov, hpw, _⟩ := allComps_spec (simple_H m) hRn (HadjBool_iff m)
  have hS_ge_m : m ≤ S.length := S_len_ge_m (by omega) hSn hc2 ha
  have hSlen : S.length + R.length = 10 * m := by
    have h1 := filter_len_add (xs := allVtx m) (fun v => decide (v ∈ S))
    have h2 : ((allVtx m).filter (fun v => decide (v ∈ S))).length = S.length :=
      Nat.le_antisymm
        (nodup_len_le_of_subset ((allVtx_nodup m).filter _) (fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
        (nodup_len_le_of_subset hSn (fun v hv => List.mem_filter.mpr ⟨mem_allVtx v, decide_eq_true hv⟩))
    have h3 : (allVtx m).filter (fun v => !decide (v ∈ S)) = R := by
      apply List.filter_congr; intro v _; by_cases hv : v ∈ S <;> simp [hv]
    rw [allVtx_length m, h2, h3] at h1; exact h1
  have hab_le5 : (singCol R cs false).length + (singCol R cs true).length ≤ 5 := sing_len_sum_le_5 hsub hclo
  change (singCol R cs true).length ≤ (singCol R cs false).length at hge
  by_cases ha0 : (singCol R cs false).length = 0
  · have hb0 : (singCol R cs true).length = 0 := by omega
    have hnoS : ∀ C ∈ cs, 2 ≤ (posSet C).length := fun C hC => by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hne C hC)
      have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem ((mem_posSet_iff C (v.1, v.2.1)).mpr ⟨v.2.2, hv⟩)
      by_cases he : (posSet C).length = 1
      · have hm_sc : v.2.2 ∈ singCol R cs v.1 :=
          (mem_singCol_iff R cs v.1 v.2.2).mpr ⟨C, hC, he, (v.1, v.2.1),
            (mem_posSet_iff C _).mpr ⟨v.2.2, hv⟩, rfl, (mem_posPal_iff R v.1 v.2.1 v.2.2).mpr (hsub C hC _ hv)⟩
        cases hs : v.1 <;> rw [hs] at hm_sc
        · have := List.length_pos_of_mem hm_sc; omega
        · have := List.length_pos_of_mem hm_sc; omega
      · omega
    exact cut_case_00 hm hodd hRn hS_ge_m hSlen hsub hclo hcov hpw hc_le rfl hnoS
  · by_cases hb1 : (singCol R cs true).length ≤ 1
    · have ha1' : 1 ≤ (singCol R cs false).length := Nat.pos_of_ne_zero ha0
      exact cut_case_1b hm hodd hRn hSlen hne hsub hclo hcov hpw hc_le rfl ha1' hb1
    · have hb2 : (singCol R cs true).length = 2 := by omega
      by_cases ha2 : (singCol R cs false).length = 2
      · have hA := cut_side_b2_ge12 hm hodd hsub hclo hcov hpw false ha2 (by simpa using hb2)
        have hB := cut_side_b2_ge12 hm hodd hsub hclo hcov hpw true hb2 (by simpa using ha2)
        have hpv := sum_posVal_le_D6 hRn hSlen hne hsub hclo hcov hpw
        rw [allPos_sum_split] at hpv
        have hc_int : (c : Int) ≤ (cs.length : Int) := by exact_mod_cast hc_le
        have hA'' : 12 ≤ ((List.finRange m).map (fun i => posVal R cs (false, i))).sum := hA
        have hB'' : 12 ≤ ((List.finRange m).map (fun i => posVal R cs (true, i))).sum := hB
        have hpv' : ((List.finRange m).map (fun i => posVal R cs (false, i))).sum +
            ((List.finRange m).map (fun i => posVal R cs (true, i))).sum ≤
            6 * (S.length : Int) - 24 * (cs.length : Int) := hpv
        omega
      · have ha3 : (singCol R cs false).length = 3 := by omega
        exact cut_case_32_ok hm hodd hRn hSlen hne hsub hconn hclo hcov hpw hc_le ha3 hb2

/-- Main cut theorem: every vertex cut `S` of `H_m` (odd `m >= 301`) leaving
    `c >= 2` components has size `|S| >= 4c + 3`. -/
theorem H_cut_lower_bound {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1)
    (S : List (Vtx m)) (hSn : S.Nodup) (c : Nat) (hc2 : 2 ≤ c)
    (ha : AtLeastG (Hadj m) S c) : 4 * c + 3 ≤ S.length := by
  let R := (allVtx m).filter (fun v => decide (v ∉ S))
  let cs := allComps (HadjBool m) R
  by_cases hge : (singCol R cs true).length ≤ (singCol R cs false).length
  · exact H_cut_lower_bound_wlog hm hodd S hSn c hc2 ha hge
  · -- Apply flipV involution: swaps sides A/B and negates colours
    let S' := S.map flipV
    have hS'n : S'.Nodup := nodup_map_inj hSn (fun u v h => by
      have := congrArg flipV h; simpa [flipV_invol] using this)
    have hreach_flip : ∀ a b : Vtx m, ReachG (Hadj m) S' a b → ReachG (Hadj m) S (flipV a) (flipV b) := by
      intro a b hrr; induction hrr with
      | refl ha' =>
        exact .refl (fun hm' => ha' (List.mem_map.mpr ⟨flipV a, hm', flipV_invol a⟩))
      | @step w z _ he hz ih =>
        exact .step ih ((flipV_adj w z).mpr he) (fun hm' => hz (List.mem_map.mpr ⟨flipV z, hm', flipV_invol z⟩))
    have ha' : AtLeastG (Hadj m) S' c := by
      obtain ⟨r, hr, hsep⟩ := ha
      refine ⟨fun i => flipV (r i), ?_, ?_⟩
      · intro i hm'
        rcases List.mem_map.mp hm' with ⟨w, hw, heq⟩
        have : w = r i := by have := congrArg flipV heq; simpa [flipV_invol] using this
        exact hr i (this ▸ hw)
      · intro i j hij hr'
        have := hreach_flip _ _ hr'
        simp only [flipV_invol] at this
        exact hsep i j hij this
    let R' := (allVtx m).filter (fun v => decide (v ∉ S'))
    let cs' := allComps (HadjBool m) R'
    have hR_eq : ∀ v : Vtx m, v ∈ R' ↔ flipV v ∈ R := fun v => by
      simp only [R', R, List.mem_filter, mem_allVtx, true_and, decide_eq_true_eq, S', List.mem_map]
      constructor
      · intro h hn; exact h ⟨flipV v, hn, flipV_invol v⟩
      · rintro h ⟨w, hw, hwe⟩
        have heq : flipV (flipV w) = flipV v := congrArg flipV hwe
        rw [flipV_invol] at heq
        exact h (heq.symm ▸ hw)
    have hRn : R.Nodup := (allVtx_nodup m).filter _
    have hR'n : R'.Nodup := (allVtx_nodup m).filter _
    obtain ⟨_, _, hsub, hconn, hclo, hcov, hpw, _⟩ := allComps_spec (simple_H m) hRn (HadjBool_iff m)
    obtain ⟨_, _, hsub', hconn', hclo', hcov', hpw', _⟩ := allComps_spec (simple_H m) hR'n (HadjBool_iff m)
    have hreachIn_flip : ∀ a b : Vtx m, ReachIn (Hadj m) R' a b → ReachIn (Hadj m) R (flipV a) (flipV b) := by
      intro a b hrr; induction hrr with
      | refl ha' => exact .refl ((hR_eq _).mp ha')
      | @step w z _ he hz ih => exact .step ih ((flipV_adj w z).mpr he) ((hR_eq _).mp hz)
    have hreachIn_unflip : ∀ a b : Vtx m, ReachIn (Hadj m) R a b → ReachIn (Hadj m) R' (flipV a) (flipV b) := by
      intro a b hrr; induction hrr with
      | refl ha' => exact .refl ((hR_eq _).mpr (by simpa [flipV_invol] using ha'))
      | @step w z _ he hz ih =>
        exact .step ih ((flipV_adj w z).mpr (by simpa [flipV_invol] using he))
          ((hR_eq _).mpr (by simpa [flipV_invol] using hz))
    -- Bijection between singCol R' cs' (!s) and (singCol R cs s).map Neg.neg
    have hsing_flip : ∀ (s : Bool), (singCol R' cs' (!s)).length = (singCol R cs s).length := by
      intro s
      have hmem : ∀ x : Z5, x ∈ singCol R' cs' (!s) ↔ (-x) ∈ singCol R cs s := fun x => by
        constructor
        · intro hx
          obtain ⟨C', hC', h1', ⟨s', i⟩, hp', hs', hxp'⟩ := (mem_singCol_iff R' cs' (!s) x).mp hx
          have hs_eq : s' = !s := hs'
          subst hs_eq
          have hv' : (!s, i, x) ∈ C' := pos_all_in_comp hsub' hclo' hC' hp' hxp'
          have hfv_R : flipV (!s, i, x) ∈ R := (hR_eq _).mp (hsub' C' hC' _ hv')
          obtain ⟨C, hC, hfv_C⟩ := hcov (flipV (!s, i, x)) hfv_R
          have hpos_C : (posSet C).length = 1 := by
            have h1 : 1 ≤ (posSet C).length := List.length_pos_of_mem ((mem_posSet_iff C (s, i)).mpr ⟨-x, by simpa [flipV] using hfv_C⟩)
            have hle1 : (posSet C).length ≤ 1 := by
              have hsub_si : ∀ p ∈ posSet C, p = (s, i) := fun p hp => by
                obtain ⟨y, hy⟩ := (mem_posSet_iff C p).mp hp
                have hrr := hreachIn_unflip _ _ (hconn C hC _ hfv_C _ hy)
                simp only [flipV_invol] at hrr
                have hmem_C' : ∀ a b : Vtx m, ReachIn (Hadj m) R' a b → a ∈ C' → b ∈ C' := by
                  intro a b hr; induction hr with
                  | refl _ => intro h; exact h
                  | @step w z _ he hz ih => intro h; exact hclo' C' hC' _ (ih h) _ hz he
                have hy' := hmem_C' _ _ hrr hv'
                have hfp : (!p.1, p.2) ∈ posSet C' := (mem_posSet_iff C' (!p.1, p.2)).mpr ⟨-y, hy'⟩
                have hfp_eq : (!p.1, p.2) = (!s, i) := Classical.byContradiction (fun hne => by
                  have hle := nodup_len_le_of_subset (ys := posSet C') (by simp [hne] : ([(!p.1, p.2), (!s, i)]).Nodup)
                    (fun w hw => by simp at hw; rcases hw with rfl | rfl <;> assumption)
                  simp at hle; omega)
                have hfst : (!p.1) = (!s) := congrArg Prod.fst hfp_eq
                have hsnd : p.2 = i := congrArg Prod.snd hfp_eq
                have hfst' : p.1 = s := by
                  cases hp1 : p.1 <;> cases hs1 : s <;> simp [hp1, hs1] at hfst ⊢
                exact Prod.ext hfst' hsnd
              have hle := nodup_len_le_of_subset (ys := [(s, i)]) (posSet_nodup C) (fun p hp => by simp [hsub_si p hp])
              simpa using hle
            omega
          exact (mem_singCol_iff R cs s (-x)).mpr ⟨C, hC, hpos_C, (s, i),
            (mem_posSet_iff C (s, i)).mpr ⟨-x, by simpa [flipV] using hfv_C⟩, rfl,
            (mem_posPal_iff R s i (-x)).mpr (by simpa [flipV] using hfv_R)⟩
        · intro hx
          obtain ⟨C, hC, h1, ⟨s', i⟩, hp, hs', hxp⟩ := (mem_singCol_iff R cs s (-x)).mp hx
          have hs_eq : s' = s := hs'
          subst s'
          have hv : (s, i, -x) ∈ C := pos_all_in_comp hsub hclo hC hp hxp
          have hfv_R' : flipV (s, i, -x) ∈ R' := (hR_eq _).mpr (by simpa [flipV_invol] using hsub C hC _ hv)
          obtain ⟨C', hC', hfv_C'⟩ := hcov' (flipV (s, i, -x)) hfv_R'
          have hx_eq : flipV (s, i, -x) = (!s, i, x) := by simp [flipV, z5_neg_invol]
          rw [hx_eq] at hfv_C' hfv_R'
          have hpos_C' : (posSet C').length = 1 := by
            have h1' : 1 ≤ (posSet C').length := List.length_pos_of_mem ((mem_posSet_iff C' (!s, i)).mpr ⟨x, hfv_C'⟩)
            have hle1 : (posSet C').length ≤ 1 := by
              have hsub_si : ∀ p ∈ posSet C', p = (!s, i) := fun p hp => by
                obtain ⟨y, hy⟩ := (mem_posSet_iff C' p).mp hp
                have hrr := hreachIn_flip _ _ (hconn' C' hC' _ hfv_C' _ hy)
                have hfe : flipV (!s, i, x) = (s, i, -x) := by simp [flipV]
                rw [hfe] at hrr
                have hmem_C : ∀ a b : Vtx m, ReachIn (Hadj m) R a b → a ∈ C → b ∈ C := by
                  intro a b hr; induction hr with
                  | refl _ => intro h; exact h
                  | @step w z _ he hz ih => intro h; exact hclo C hC _ (ih h) _ hz he
                have hy' := hmem_C _ _ hrr hv
                have hfp : (!p.1, p.2) ∈ posSet C := (mem_posSet_iff C (!p.1, p.2)).mpr ⟨-y, hy'⟩
                have hfp_eq : (!p.1, p.2) = (s, i) := Classical.byContradiction (fun hne => by
                  have hle := nodup_len_le_of_subset (ys := posSet C) (by simp [hne] : ([(!p.1, p.2), (s, i)]).Nodup)
                    (fun w hw => by simp at hw; rcases hw with rfl | rfl <;> assumption)
                  simp at hle; omega)
                have hfst : (!p.1) = s := congrArg Prod.fst hfp_eq
                have hsnd : p.2 = i := congrArg Prod.snd hfp_eq
                have hfst' : p.1 = !s := by
                  cases hp1 : p.1 <;> cases hs1 : s <;> simp [hp1, hs1] at hfst ⊢
                exact Prod.ext hfst' hsnd
              have hle := nodup_len_le_of_subset (ys := [(!s, i)]) (posSet_nodup C') (fun p hp => by simp [hsub_si p hp])
              simpa using hle
            omega
          exact (mem_singCol_iff R' cs' (!s) x).mpr ⟨C', hC', hpos_C', (!s, i),
            (mem_posSet_iff C' (!s, i)).mpr ⟨x, hfv_C'⟩, rfl,
            (mem_posPal_iff R' (!s) i x).mpr hfv_R'⟩
      have hnd1 := nodup_map_inj (singCol_nodup R' cs' (!s)) (f := fun t : Z5 => -t) (fun x y h => by
        have h' : -(-x) = -(-y) := congrArg (fun t : Z5 => -t) h; rwa [z5_neg_invol, z5_neg_invol] at h')
      have hle1 := nodup_len_le_of_subset (ys := singCol R cs s) hnd1 (fun z hz => by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact (hmem x).mp hx)
      have hnd2 := nodup_map_inj (singCol_nodup R cs s) (f := fun t : Z5 => -t) (fun x y h => by
        have h' : -(-x) = -(-y) := congrArg (fun t : Z5 => -t) h; rwa [z5_neg_invol, z5_neg_invol] at h')
      have hle2 := nodup_len_le_of_subset (ys := singCol R' cs' (!s)) hnd2 (fun z hz => by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact (hmem (-x)).mpr (by simpa [z5_neg_invol] using hx))
      rw [List.length_map] at hle1 hle2; omega
    have hge' : (singCol R' cs' true).length ≤ (singCol R' cs' false).length := by
      have h1 := hsing_flip false; simp only [Bool.not_false] at h1
      have h2 := hsing_flip true; simp only [Bool.not_true] at h2
      omega
    have hres := H_cut_lower_bound_wlog hm hodd S' hS'n c hc2 ha' hge'
    simpa [S'] using hres

end FixedFour
