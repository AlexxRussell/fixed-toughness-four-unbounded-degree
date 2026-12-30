module
public import FixedFour.Graph

/-! Shared Z/5, cyclic position, palette, component-sum, and basic cut bounds
    for `H_m` (`|S| >= m`, `c <= 2m - 1`, at most 10 marked components). -/
@[expose] public section
namespace FixedFour

/-! ## Elementary `Z/5` lemmas -/

theorem z5_constrained_of_three {xs : List Z5} (hn : xs.Nodup) (hlen : 3 ≤ xs.length) :
    ∃ x : Z5, x ∈ xs ∧ x + 2 ∈ xs := by
  apply Classical.byContradiction
  intro hno
  cases hx : xs with
  | nil => rw [hx] at hlen; simp at hlen
  | cons a rest =>
    have hforb1 : a + 2 ∉ xs := fun hm => hno ⟨a, by rw [hx]; simp, hm⟩
    have hforb2 : a + 3 ∉ xs := fun hm =>
      hno ⟨a + 3, hm, by
        have : a + 3 + 2 = a := (by decide : ∀ z : Z5, z + 3 + 2 = z) a
        rw [this, hx]; simp⟩
    have hsub3 : ∀ y ∈ xs, y = a ∨ y = a + 1 ∨ y = a + 4 := by
      intro y hy
      have hne2 : y ≠ a + 2 := fun e => hforb1 (e ▸ hy)
      have hne3 : y ≠ a + 3 := fun e => hforb2 (e ▸ hy)
      exact (by decide : ∀ z y : Z5, y ≠ z + 2 → y ≠ z + 3 → y = z ∨ y = z + 1 ∨ y = z + 4) a y hne2 hne3
    by_cases h1 : a + 1 ∈ xs
    · have h4 : a + 4 ∉ xs := fun hm =>
        hno ⟨a + 4, hm, by
          have : a + 4 + 2 = a + 1 := (by decide : ∀ z : Z5, z + 4 + 2 = z + 1) a
          rwa [this]⟩
      have hle := nodup_len_le_of_subset (ys := [a, a + 1]) hn (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hsub3 y hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (h4 hy))
      simp at hle; omega
    · have hle := nodup_len_le_of_subset (ys := [a, a + 4]) hn (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hsub3 y hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (h1 hy)
        · exact Or.inr rfl)
      simp at hle; omega

theorem z5_double_A_left : ∀ x c : Z5, c ≠ x → c ≠ x + 1 → c + 2 ≠ x → c + 2 ≠ x + 1 → c = x + 2 := by decide
theorem z5_double_A_right : ∀ x c : Z5, c ≠ x → c ≠ x + 1 → c ≠ x + 2 → c ≠ x + 1 + 2 → c = x + 4 := by decide
theorem z5_double_B_left : ∀ x c : Z5, c ≠ x → c ≠ x + 1 → x ≠ c - 2 → x + 1 ≠ c - 2 → c = x + 4 := by decide
theorem z5_double_B_right : ∀ x c : Z5, c ≠ x → c ≠ x + 1 → c ≠ x - 2 → c ≠ x + 1 - 2 → c = x + 2 := by decide
theorem z5_pair_unconstr : ∀ x y : Z5, x ≠ y → y ≠ x + 2 → x ≠ y + 2 → y = x + 1 ∨ x = y + 1 := by decide
theorem z5_avoid_hits_LR : ∀ x y1 y2 : Z5, y1 ≠ y2 → y1 ≠ x → y1 ≠ x + 1 → y2 ≠ x → y2 ≠ x + 1 →
    y1 = x + 2 ∨ y2 = x + 2 ∨ y1 = x + 4 ∨ y2 = x + 4 := by decide
theorem z5_avoid_hits_LR_B : ∀ x y1 y2 : Z5, y1 ≠ y2 → y1 ≠ x → y1 ≠ x + 1 → y2 ≠ x → y2 ≠ x + 1 →
    y1 = x + 4 ∨ y2 = x + 4 ∨ y1 = x + 2 ∨ y2 = x + 2 := by decide
theorem z5_flanked_A : ∀ x c : Z5, c ≠ x → c ≠ x + 2 → c + 2 ≠ x → c = x + 1 ∨ c = x + 4 := by decide
theorem z5_pair_in_three_except :
    ∀ x y z : Z5, x ≠ y → x ≠ z → y ≠ z →
      ¬((x = z + 2 ∨ z = x + 2) ∨ (y = z + 2 ∨ z = y + 2)) →
      (y = x + 2 ∨ x = y + 2) := by decide
theorem z5_sub2_eq_add3 : ∀ x : Z5, x - 2 = x + 3 := by decide
theorem z5_add2_sub2 : ∀ x : Z5, (x + 2) - 2 = x := by decide
theorem z5_ne_add2 : ∀ x : Z5, x ≠ x + 2 := by decide
theorem z5_add2_ne : ∀ x : Z5, x + 2 ≠ x := by decide
theorem z5_neg_invol : ∀ x : Z5, -(-x) = x := by decide
theorem z5_constr_pair_unique :
    ∀ a b c d : Z5,
      a ≠ b → a ≠ c → b ≠ c →
      ¬(c = a + 2 ∨ a = c + 2) → ¬(c = b + 2 ∨ b = c + 2) →
      (d = a ∨ d = b ∨ d = c) → (d + 2 = a ∨ d + 2 = b ∨ d + 2 = c) →
      (d = a ∧ d + 2 = b) ∨ (d = b ∧ d + 2 = a) := by
  intro a b c d hab hac hbc hca hcb hd hd2
  rcases hd with rfl | rfl | rfl <;> rcases hd2 with h | h | h
  · exact False.elim (z5_add2_ne d h)
  · exact Or.inl ⟨rfl, h⟩
  · exact False.elim (hca (Or.inl h.symm))
  · exact Or.inr ⟨rfl, h⟩
  · exact False.elim (z5_add2_ne d h)
  · exact False.elim (hcb (Or.inl h.symm))
  · exact False.elim (hca (Or.inr h.symm))
  · exact False.elim (hcb (Or.inr h.symm))
  · exact False.elim (z5_add2_ne d h)

/-! ## Cyclic position arithmetic -/

def prevPos {m : Nat} (hm : 2 ≤ m) (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m - 1 else i.val - 1, by split <;> omega⟩

def nextPos {m : Nat} (hm : 2 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

theorem fwdDist_prev_next {m : Nat} (hm : 2 ≤ m) (i : Fin m) :
    fwdDist m (prevPos hm i) i = 1 ∧ fwdDist m i (nextPos hm i) = 1 := by
  constructor
  · rw [fwdDist_one_iff hm]; unfold prevPos; dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    · simp only [h0, ↓reduceIte]; rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  · rw [fwdDist_one_iff hm]; rfl

theorem prevPos_inj {m : Nat} (hm : 2 ≤ m) {i j : Fin m} (h : prevPos hm i = prevPos hm j) : i = j := by
  have hv := congrArg Fin.val h; unfold prevPos at hv; dsimp only at hv
  apply Fin.ext; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj] at hv <;> omega

theorem nextPos_inj {m : Nat} (hm : 2 ≤ m) {i j : Fin m} (h : nextPos hm i = nextPos hm j) : i = j := by
  have hv := congrArg Fin.val h; unfold nextPos at hv; dsimp only at hv
  apply Fin.ext
  by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
  · rw [Nat.mod_eq_of_lt hi, show j.val + 1 = m by omega, Nat.mod_self] at hv; omega
  · rw [show i.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
  · omega

theorem prev_next_cancel {m : Nat} (hm : 2 ≤ m) (i : Fin m) :
    prevPos hm (nextPos hm i) = i ∧ nextPos hm (prevPos hm i) = i := by
  constructor
  · apply Fin.ext; unfold prevPos nextPos; dsimp only
    by_cases hlt : i.val + 1 < m
    · simp only [Nat.mod_eq_of_lt hlt]; split <;> omega
    · have hm_eq : i.val + 1 = m := by omega
      simp only [hm_eq, Nat.mod_self, ↓reduceIte]; omega
  · apply Fin.ext; unfold prevPos nextPos; dsimp only
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    · simp only [h0, ↓reduceIte]; rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

theorem prev_ne_self {m : Nat} (hm : 3 ≤ m) (i : Fin m) : prevPos (by omega) i ≠ i := by
  intro e; have hv := congrArg Fin.val e; unfold prevPos at hv; dsimp only at hv
  by_cases h0 : i.val = 0 <;> simp [h0] at hv <;> omega

theorem next_ne_self {m : Nat} (hm : 3 ≤ m) (i : Fin m) : nextPos (by omega) i ≠ i := by
  intro e; have hv := congrArg Fin.val e; unfold nextPos at hv; dsimp only at hv
  by_cases hlt : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega

theorem prev_ne_next {m : Nat} (hm : 3 ≤ m) (i : Fin m) :
    prevPos (by omega) i ≠ nextPos (by omega) i := by
  intro e; have hv := congrArg Fin.val e; unfold prevPos nextPos at hv; dsimp only at hv
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · simp only [h0, ↓reduceIte] at hv
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega

theorem odd_cycle_needs_three_colors {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (col : Fin m → Z5) (hprop : ∀ i : Fin m, col i ≠ col (nextPos (by omega) i)) :
    ¬ (∃ c1 c2 : Z5, ∀ i : Fin m, col i = c1 ∨ col i = c2) := by
  rintro ⟨c1, c2, h2⟩
  have hm2 : 2 ≤ m := by omega
  let p0 : Fin m := ⟨0, by omega⟩
  have halt : ∀ t : Nat, (ht : t < m) →
      (t % 2 = 0 → col ⟨t, ht⟩ = col p0) ∧
      (t % 2 = 1 → col ⟨t, ht⟩ ≠ col p0) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ t ih =>
      intro ht
      have htn : nextPos hm2 ⟨t, by omega⟩ = ⟨t + 1, ht⟩ := by
        apply Fin.ext; unfold nextPos; dsimp only; exact Nat.mod_eq_of_lt ht
      have hne : col ⟨t, by omega⟩ ≠ col ⟨t + 1, ht⟩ := htn ▸ hprop ⟨t, by omega⟩
      have hih := ih (by omega)
      constructor
      · intro hpar
        have h1 : col ⟨t, by omega⟩ ≠ col p0 := hih.2 (by omega)
        rcases h2 p0 with hp | hp <;> rcases h2 ⟨t, by omega⟩ with ht' | ht' <;>
          rcases h2 ⟨t + 1, ht⟩ with hs | hs <;> simp_all
      · intro hpar
        have h1 : col ⟨t, by omega⟩ = col p0 := hih.1 (by omega)
        rw [← h1]; exact hne.symm
  have hlast : col ⟨m - 1, by omega⟩ = col p0 := (halt (m - 1) (by omega)).1 (by omega)
  have hwrap : nextPos hm2 ⟨m - 1, by omega⟩ = p0 := by
    apply Fin.ext; unfold nextPos; dsimp only [p0]
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  exact hprop ⟨m - 1, by omega⟩ (by rw [hwrap]; exact hlast)

theorem nonconsec_card_le_half {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (P : Fin m → Bool) (hnc : ∀ i : Fin m, P i = true → P (nextPos (by omega) i) = false) :
    ((List.finRange m).filter P).length ≤ m / 2 := by
  have hm2 : 2 ≤ m := by omega
  let A := (List.finRange m).filter P
  let B := A.map (nextPos hm2)
  have hAn : A.Nodup := (List.nodup_finRange m).filter _
  have hBn : B.Nodup := nodup_map_inj hAn (fun _ _ h => nextPos_inj hm2 h)
  have hdisj : ∀ x ∈ A, x ∉ B := by
    intro x hx hxb
    rcases List.mem_map.mp hxb with ⟨y, hy, rfl⟩
    have hPy : P y = true := (List.mem_filter.mp hy).2
    have hPx : P (nextPos hm2 y) = true := (List.mem_filter.mp hx).2
    rw [hnc y hPy] at hPx; cases hPx
  have hnd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hAn, hBn, fun x hx y hy h => hdisj x hx (h ▸ hy)⟩
  have hle := nodup_len_le_of_subset hnd (fun x _ => List.mem_finRange x)
  rw [List.length_append, List.length_map, List.length_finRange] at hle
  change A.length ≤ m / 2; omega

theorem double_count_flanked {m : Nat} (hm : 3 ≤ m) (P : Fin m → Bool)
    (hnc : ∀ i : Fin m, P i = true → P (nextPos (by omega) i) = false) :
    2 * ((List.finRange m).filter P).length ≤
      (m - ((List.finRange m).filter P).length) +
      ((List.finRange m).filter (fun i => P (prevPos (by omega) i) && P (nextPos (by omega) i))).length := by
  have hm2 : 2 ≤ m := by omega
  let A := (List.finRange m).filter P
  let L := A.map (nextPos hm2)
  let R := A.map (prevPos hm2)
  let N := (List.finRange m).filter (fun i => !P i)
  have hAn : A.Nodup := (List.nodup_finRange m).filter _
  have hLn : L.Nodup := nodup_map_inj hAn (fun _ _ h => nextPos_inj hm2 h)
  have hRn : R.Nodup := nodup_map_inj hAn (fun _ _ h => prevPos_inj hm2 h)
  have hLsub : ∀ x ∈ L, x ∈ N := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hnc y (List.mem_filter.mp hy).2]⟩
  have hRsub : ∀ x ∈ R, x ∈ N := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    cases hP : P (prevPos hm2 y)
    · rfl
    · have := hnc _ hP; rw [(prev_next_cancel hm2 y).2] at this
      have hy' := (List.mem_filter.mp hy).2; rw [this] at hy'; cases hy'
  have hcap : ∀ xs : List (Fin m), xs.Nodup →
      (xs.filter (fun x => decide (x ∈ L))).length + (xs.filter (fun x => decide (x ∈ R))).length ≤
      xs.length + (xs.filter (fun x => decide (x ∈ L ∧ x ∈ R))).length := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hn; rw [List.nodup_cons] at hn; have hih := ih hn.2
      by_cases h1 : a ∈ L <;> by_cases h2 : a ∈ R <;> simp [h1, h2] at hih ⊢ <;> omega
  have h1 := hcap N ((List.nodup_finRange m).filter _)
  have hLlen : (N.filter (fun x => decide (x ∈ L))).length = A.length := by
    have heq : (N.filter (fun x => decide (x ∈ L))).length = L.length := Nat.le_antisymm
      (nodup_len_le_of_subset (((List.nodup_finRange m).filter _).filter _) (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2))
      (nodup_len_le_of_subset hLn (fun x hx => List.mem_filter.mpr ⟨hLsub x hx, decide_eq_true hx⟩))
    rw [heq]; exact List.length_map _
  have hRlen : (N.filter (fun x => decide (x ∈ R))).length = A.length := by
    have heq : (N.filter (fun x => decide (x ∈ R))).length = R.length := Nat.le_antisymm
      (nodup_len_le_of_subset (((List.nodup_finRange m).filter _).filter _) (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2))
      (nodup_len_le_of_subset hRn (fun x hx => List.mem_filter.mpr ⟨hRsub x hx, decide_eq_true hx⟩))
    rw [heq]; exact List.length_map _
  have hIlen : (N.filter (fun x => decide (x ∈ L ∧ x ∈ R))).length ≤
      ((List.finRange m).filter (fun i => P (prevPos hm2 i) && P (nextPos hm2 i))).length := by
    refine nodup_len_le_of_subset (((List.nodup_finRange m).filter _).filter _) (fun x hx => ?_)
    obtain ⟨hL, hR⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    rcases List.mem_map.mp hL with ⟨y1, hy1, hxy1⟩
    rcases List.mem_map.mp hR with ⟨y2, hy2, hxy2⟩
    have hpy : prevPos hm2 x = y1 := by rw [← hxy1, (prev_next_cancel hm2 y1).1]
    have hny : nextPos hm2 x = y2 := by rw [← hxy2, (prev_next_cancel hm2 y2).2]
    refine List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩
    simp only [Bool.and_eq_true, hpy, hny]
    exact ⟨(List.mem_filter.mp hy1).2, (List.mem_filter.mp hy2).2⟩
  have hpart : A.length + N.length = m := by
    have := filter_len_add (xs := List.finRange m) P; rwa [List.length_finRange] at this
  rw [hLlen, hRlen] at h1
  change 2 * A.length ≤ (m - A.length) +
    ((List.finRange m).filter (fun i => P (prevPos hm2 i) && P (nextPos hm2 i))).length
  omega

theorem triple_hits_large {m : Nat} (hm : 3 ≤ m) (isL : Fin m → Bool)
    (hno3 : ∀ i : Fin m, isL i = true ∨ isL (nextPos (by omega) i) = true ∨
      isL (nextPos (by omega) (nextPos (by omega) i)) = true) :
    m ≤ 3 * ((List.finRange m).filter isL).length := by
  have hm2 : 2 ≤ m := by omega
  let L := (List.finRange m).filter isL
  let L1 := L.map (prevPos hm2)
  let L2 := L.map (fun i => prevPos hm2 (prevPos hm2 i))
  have hcov : ∀ i ∈ List.finRange m, i ∈ L ++ L1 ++ L2 := by
    intro i _
    rcases hno3 i with h0 | h1 | h2
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨List.mem_finRange _, h0⟩))))
    · refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr ?_))))
      exact ⟨nextPos hm2 i, List.mem_filter.mpr ⟨List.mem_finRange _, h1⟩, (prev_next_cancel hm2 i).1⟩
    · refine List.mem_append.mpr (.inr (List.mem_map.mpr ?_))
      exact ⟨nextPos hm2 (nextPos hm2 i), List.mem_filter.mpr ⟨List.mem_finRange _, h2⟩,
        by rw [(prev_next_cancel hm2 _).1, (prev_next_cancel hm2 i).1]⟩
  have hle := nodup_len_le_of_subset (List.nodup_finRange m) hcov
  rw [List.length_finRange, List.length_append, List.length_append, List.length_map, List.length_map] at hle
  change m ≤ 3 * L.length; omega

def stepFwd {m : Nat} (hm : 2 ≤ m) (s : Fin m) : Nat → Fin m
  | 0 => s
  | t + 1 => nextPos hm (stepFwd hm s t)

def stepBwd {m : Nat} (hm : 2 ≤ m) (s : Fin m) : Nat → Fin m
  | 0 => s
  | t + 1 => prevPos hm (stepBwd hm s t)

theorem stepFwd_val {m : Nat} (hm : 2 ≤ m) (a : Fin m) :
    ∀ d : Nat, (stepFwd hm a d).val = (a.val + d) % m
  | 0 => by simp [stepFwd, Nat.mod_eq_of_lt a.isLt]
  | d + 1 => by
    change (nextPos hm (stepFwd hm a d)).val = (a.val + (d + 1)) % m
    unfold nextPos; dsimp only; rw [stepFwd_val hm a d, Nat.mod_add_mod, Nat.add_assoc]

theorem stepFwd_dist {m : Nat} (hm : 2 ≤ m) (a b : Fin m) :
    stepFwd hm a (fwdDist m a b) = b := by
  apply Fin.ext; rw [stepFwd_val]
  by_cases h : a.val ≤ b.val
  · rw [fwdDist_eq_of_le h, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  · rw [fwdDist_eq_of_gt (by omega), show a.val + (b.val + m - a.val) = b.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

theorem stepBwd_dist {m : Nat} (hm : 2 ≤ m) (a b : Fin m) :
    stepBwd hm a (fwdDist m b a) = b := by
  have hcomm : ∀ d (s : Fin m), stepFwd hm (prevPos hm s) d = prevPos hm (stepFwd hm s d) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro s; change nextPos hm (stepFwd hm (prevPos hm s) d) = prevPos hm (nextPos hm (stepFwd hm s d))
      rw [ih s, (prev_next_cancel hm _).1, (prev_next_cancel hm _).2]
  have hinv : ∀ d (s : Fin m), stepFwd hm (stepBwd hm s d) d = s := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro s; change nextPos hm (stepFwd hm (prevPos hm (stepBwd hm s d)) d) = s
      rw [hcomm d, (prev_next_cancel hm _).2, ih s]
  have hinj : ∀ d {p q : Fin m}, stepFwd hm p d = stepFwd hm q d → p = q := by
    intro d; induction d with
    | zero => intro _ _ h; exact h
    | succ d ih => intro _ _ h; exact ih (nextPos_inj hm h)
  exact hinj (fwdDist m b a) ((hinv (fwdDist m b a) a).trans (stepFwd_dist hm b a).symm)

theorem two_boundary_large {m : Nat} (hm : 3 ≤ m) (isL : Fin m → Bool)
    (hge2 : 2 ≤ ((List.finRange m).filter isL).length)
    (hexF : ∃ j : Fin m, isL j = false) :
    2 ≤ ((List.finRange m).filter (fun i => isL i && (!isL (prevPos (by omega) i) || !isL (nextPos (by omega) i)))).length := by
  have hm2 : 2 ≤ m := by omega
  let bdy := fun i : Fin m => isL i && (!isL (prevPos hm2 i) || !isL (nextPos hm2 i))
  have hwalk_fwd : ∀ (a : Fin m), isL a = false → ∀ (t : Nat), isL (stepFwd hm2 a t) = true →
      ∃ k, k ≤ t ∧ isL (stepFwd hm2 a k) = true ∧ isL (prevPos hm2 (stepFwd hm2 a k)) = false := by
    intro a ha t; induction t with
    | zero => intro h; change isL a = true at h; rw [ha] at h; cases h
    | succ t ih =>
      intro h
      cases hprev : isL (stepFwd hm2 a t)
      · exact ⟨t + 1, Nat.le_refl _, h, by change isL (prevPos hm2 (nextPos hm2 (stepFwd hm2 a t))) = false; rwa [(prev_next_cancel hm2 _).1]⟩
      · obtain ⟨k, hkt, h1, h2⟩ := ih hprev; exact ⟨k, by omega, h1, h2⟩
  have hwalk_bwd : ∀ (a : Fin m), isL a = false → ∀ (t : Nat), isL (stepBwd hm2 a t) = true →
      ∃ k, k ≤ t ∧ isL (stepBwd hm2 a k) = true ∧ isL (nextPos hm2 (stepBwd hm2 a k)) = false := by
    intro a ha t; induction t with
    | zero => intro h; change isL a = true at h; rw [ha] at h; cases h
    | succ t ih =>
      intro h
      cases hprev : isL (stepBwd hm2 a t)
      · exact ⟨t + 1, Nat.le_refl _, h, by change isL (nextPos hm2 (prevPos hm2 (stepBwd hm2 a t))) = false; rwa [(prev_next_cancel hm2 _).2]⟩
      · obtain ⟨k, hkt, h1, h2⟩ := ih hprev; exact ⟨k, by omega, h1, h2⟩
  obtain ⟨j, hj⟩ := hexF
  have hexL : ∃ x : Fin m, isL x = true := by
    cases hfl : (List.finRange m).filter isL with
    | nil => rw [hfl] at hge2; simp at hge2
    | cons x _ => exact ⟨x, (List.mem_filter.mp (by rw [hfl]; simp : x ∈ (List.finRange m).filter isL)).2⟩
  obtain ⟨x, hx⟩ := hexL
  obtain ⟨k1, _, h1T, h1F⟩ := hwalk_fwd j hj (fwdDist m j x) (by rwa [stepFwd_dist])
  obtain ⟨k2, _, h2T, h2F⟩ := hwalk_bwd j hj (fwdDist m x j) (by rwa [stepBwd_dist])
  let p1 := stepFwd hm2 j k1
  let p2 := stepBwd hm2 j k2
  have hb1 : bdy p1 = true := by
    change (isL p1 && (!isL (prevPos hm2 p1) || !isL (nextPos hm2 p1))) = true
    rw [h1T, h1F]; simp
  have hb2 : bdy p2 = true := by
    change (isL p2 && (!isL (prevPos hm2 p2) || !isL (nextPos hm2 p2))) = true
    rw [h2T, h2F]; simp
  by_cases hne12 : p1 = p2
  · have hother : ∃ y : Fin m, isL y = true ∧ y ≠ p1 := Classical.byContradiction (fun hno => by
      have hle := nodup_len_le_of_subset (ys := [p1]) ((List.nodup_finRange m).filter _) (fun z hz => by
        simp; exact Classical.byContradiction (fun hne => hno ⟨z, (List.mem_filter.mp hz).2, hne⟩))
      simp at hle; omega)
    obtain ⟨y, hyT, hyp1⟩ := hother
    have hnp1 : isL (nextPos hm2 p1) = false := by rw [hne12]; exact h2F
    obtain ⟨k3, hk3, h3T, h3F⟩ := hwalk_fwd (nextPos hm2 p1) hnp1 (fwdDist m (nextPos hm2 p1) y) (by rwa [stepFwd_dist])
    let p3 := stepFwd hm2 (nextPos hm2 p1) k3
    have hnp3 : p3 ≠ p1 := fun e => by
      have hle_d : fwdDist m (nextPos hm2 p1) y < m := by
        by_cases h : nextPos hm2 p1 = y
        · subst h; rw [fwdDist_self]; omega
        · exact (fwdDist_pos_lt h).2
      have hk3_lt : k3 < m := Nat.lt_of_le_of_lt hk3 hle_d
      have hev := congrArg Fin.val e
      change (stepFwd hm2 (nextPos hm2 p1) k3).val = p1.val at hev
      rw [stepFwd_val] at hev; unfold nextPos at hev; dsimp only at hev
      rw [Nat.mod_add_mod] at hev
      have hk3_eq : k3 = m - 1 := by
        rw [Nat.add_assoc] at hev
        by_cases hlt1 : p1.val + (1 + k3) < m
        · rw [Nat.mod_eq_of_lt hlt1] at hev; omega
        · rw [show p1.val + (1 + k3) = (p1.val + (1 + k3) - m) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hev; omega
      have hd_eq : fwdDist m (nextPos hm2 p1) y = k3 := by omega
      have h1 := stepFwd_dist hm2 (nextPos hm2 p1) y
      rw [hd_eq] at h1
      exact hyp1 (h1.symm.trans e)
    have hb3 : bdy p3 = true := by
      change (isL p3 && (!isL (prevPos hm2 p3) || !isL (nextPos hm2 p3))) = true
      rw [h3T, h3F]; simp
    have hnd : ([p1, p3] : List (Fin m)).Nodup := by simp [hnp3.symm]
    have hle := nodup_len_le_of_subset (ys := (List.finRange m).filter bdy) hnd (fun z hz => by
      simp at hz; rcases hz with rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_finRange _, hb1⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _, hb3⟩)
    simpa using hle
  · have hnd : ([p1, p2] : List (Fin m)).Nodup := by simp [hne12]
    have hle := nodup_len_le_of_subset (ys := (List.finRange m).filter bdy) hnd (fun z hz => by
      simp at hz; rcases hz with rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_finRange _, hb1⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _, hb2⟩)
    simpa using hle

/-! ## Position, palette, and component infrastructure -/

def allPos (m : Nat) : List (Bool × Fin m) :=
  (List.finRange m).map (fun i => (false, i)) ++ (List.finRange m).map (fun i => (true, i))

theorem allPos_nodup (m : Nat) : (allPos m).Nodup := by
  rw [allPos, List.nodup_append]
  refine ⟨nodup_map_inj (List.nodup_finRange m) (fun _ _ h => by simpa using congrArg Prod.snd h),
    nodup_map_inj (List.nodup_finRange m) (fun _ _ h => by simpa using congrArg Prod.snd h), ?_⟩
  intro p hp q hq heq; subst heq
  rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hq with ⟨_, _, h⟩
  cases congrArg Prod.fst h

theorem mem_allPos {m : Nat} (p : Bool × Fin m) : p ∈ allPos m := by
  rcases p with ⟨s, i⟩
  cases s
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

theorem allPos_length (m : Nat) : (allPos m).length = 2 * m := by
  simp [allPos]; omega

def posPal {m : Nat} (R : List (Vtx m)) (s : Bool) (i : Fin m) : List Z5 :=
  (List.finRange 5).filter (fun x => decide ((s, i, x) ∈ R))

theorem posPal_nodup {m : Nat} (R : List (Vtx m)) (s : Bool) (i : Fin m) : (posPal R s i).Nodup :=
  (List.nodup_finRange 5).filter _

theorem mem_posPal_iff {m : Nat} (R : List (Vtx m)) (s : Bool) (i : Fin m) (x : Z5) :
    x ∈ posPal R s i ↔ (s, i, x) ∈ R := by
  simp [posPal, List.mem_finRange]

def posD {m : Nat} (R : List (Vtx m)) (s : Bool) (i : Fin m) : Nat := (posPal R s i).length

theorem posD_le_5 {m : Nat} (R : List (Vtx m)) (s : Bool) (i : Fin m) : posD R s i ≤ 5 := by
  have := nodup_len_le_of_subset (posPal_nodup R s i) (fun x _ => List.mem_finRange x)
  simpa [posD] using this

theorem sum_posD_eq_len {m : Nat} {R : List (Vtx m)} (hRn : R.Nodup) :
    ((allPos m).map (fun p => posD R p.1 p.2)).sum = R.length := by
  have haux : ∀ ps : List (Bool × Fin m),
      (ps.flatMap (fun p => (posPal R p.1 p.2).map (fun x => (p.1, p.2, x)))).length =
      (ps.map (fun p => posD R p.1 p.2)).sum := by
    intro ps; induction ps with
    | nil => simp
    | cons p rest ih => simp [List.flatMap_cons, List.length_append, posD, ih]
  let F := (allPos m).flatMap (fun p => (posPal R p.1 p.2).map (fun x => (p.1, p.2, x)))
  have hFn : F.Nodup := by
    have hnd_aux : ∀ ps : List (Bool × Fin m), ps.Nodup →
        (ps.flatMap (fun p => (posPal R p.1 p.2).map (fun x => (p.1, p.2, x)))).Nodup := by
      intro ps; induction ps with
      | nil => intro _; exact .nil
      | cons p rest ih =>
        intro hn; rw [List.nodup_cons] at hn
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj (posPal_nodup R p.1 p.2) (fun _ _ h => by simpa using congrArg (fun t : Vtx m => t.2.2) h),
          ih hn.2, ?_⟩
        intro u hu v hv heq; subst heq
        rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
        rcases List.mem_flatMap.mp hv with ⟨q, hq, hv'⟩
        rcases List.mem_map.mp hv' with ⟨y, _, hy⟩
        have hpq : q = p := by
          have h1 : q.1 = p.1 := congrArg (fun t : Vtx m => t.1) hy
          have h2 : q.2 = p.2 := by simpa using congrArg (fun t : Vtx m => t.2.1) hy
          exact Prod.ext h1 h2
        exact hn.1 (hpq ▸ hq)
    exact hnd_aux (allPos m) (allPos_nodup m)
  have heq : F.length = R.length :=
    Nat.le_antisymm
      (nodup_len_le_of_subset hFn (fun v hv => by
        rcases List.mem_flatMap.mp hv with ⟨p, _, hv'⟩
        rcases List.mem_map.mp hv' with ⟨x, hx, rfl⟩
        exact (mem_posPal_iff R p.1 p.2 x).mp hx))
      (nodup_len_le_of_subset hRn (fun v hv =>
        List.mem_flatMap.mpr ⟨(v.1, v.2.1), mem_allPos _,
          List.mem_map.mpr ⟨v.2.2, (mem_posPal_iff R v.1 v.2.1 v.2.2).mpr hv, rfl⟩⟩))
  exact (haux (allPos m)).symm.trans heq

def posSet {m : Nat} (C : List (Vtx m)) : List (Bool × Fin m) :=
  (allPos m).filter (fun p => C.any (fun v => decide (v.1 = p.1 ∧ v.2.1 = p.2)))

theorem posSet_nodup {m : Nat} (C : List (Vtx m)) : (posSet C).Nodup := (allPos_nodup m).filter _

theorem mem_posSet_iff {m : Nat} (C : List (Vtx m)) (p : Bool × Fin m) :
    p ∈ posSet C ↔ ∃ x : Z5, (p.1, p.2, x) ∈ C := by
  simp only [posSet, List.mem_filter, mem_allPos, true_and, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s, i, x⟩, hm, rfl, rfl⟩; exact ⟨x, hm⟩
  · rintro ⟨x, hm⟩; exact ⟨(p.1, p.2, x), hm, rfl, rfl⟩

def posHasConstr {m : Nat} (R : List (Vtx m)) (p : Bool × Fin m) : Bool :=
  decide (∃ x : Z5, x ∈ posPal R p.1 p.2 ∧ x + 2 ∈ posPal R p.1 p.2)

def isMarked {m : Nat} (R C : List (Vtx m)) : Bool :=
  (posSet C).any (posHasConstr R)

def charge6 (s : Nat) : Int := if s = 1 then 24 else if s = 2 then 12 else 8

theorem charge6_mul_ge_24 {s : Nat} (hs : 1 ≤ s) : (24 : Int) ≤ (s : Int) * charge6 s := by
  unfold charge6
  by_cases h1 : s = 1
  · subst h1; decide
  · by_cases h2 : s = 2
    · subst h2; decide
    · simp only [h1, h2, ↓reduceIte]; omega

/-! ### Sum helpers over `List Int` -/

theorem int_sum_map_le {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem int_sum_map_sub {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x - g x)).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem int_sum_map_const {α : Type} (xs : List α) (c : Int) :
    (xs.map (fun _ => c)).sum = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega

theorem int_sum_filter_split {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    (xs.map f).sum = ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p a <;> simp <;> omega

theorem int_sum_perm_eq {α : Type} [DecidableEq α] (g : α → Int)
    {l1 l2 : List α} (hn1 : l1.Nodup) (hn2 : l2.Nodup) (hiff : ∀ p, p ∈ l1 ↔ p ∈ l2) :
    (l1.map g).sum = (l2.map g).sum := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact False.elim (by simpa using (hiff b).mpr (by simp))
  | cons a r1 ih =>
    rw [List.nodup_cons] at hn1
    have ha2 : a ∈ l2 := (hiff a).mp (by simp)
    have hmem_er_ne : ∀ (l : List α) (p : α), l.Nodup → p ∈ l.erase a → p ≠ a := by
      intro l p hln; induction l with
      | nil => intro h; simp at h
      | cons b rb ihb =>
        rw [List.nodup_cons] at hln; intro hp
        by_cases hba : b = a
        · subst hba; simp at hp; intro e; exact hln.1 (e ▸ hp)
        · simp only [List.erase_cons, show (b == a) = false by simp [hba], Bool.false_eq_true,
            ↓reduceIte, List.mem_cons] at hp
          rcases hp with rfl | hr
          · exact hba
          · exact ihb hln.2 hr
    have hrem := ih hn1.2 (hn2.erase a) (fun p => by
      constructor
      · intro hp; exact (List.mem_erase_of_ne (fun e => hn1.1 (by rwa [← e]))).mpr ((hiff p).mp (by simp [hp]))
      · intro hp
        have hne : p ≠ a := hmem_er_ne l2 p hn2 hp
        have hp2 : p ∈ l2 := List.mem_of_mem_erase hp
        exact (List.mem_cons.mp ((hiff p).mpr hp2)).resolve_left hne)
    have hsum_er : ∀ l : List α, a ∈ l → (l.map g).sum = g a + ((l.erase a).map g).sum := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons b rb ihb =>
        intro hmem; by_cases hba : b = a
        · subst hba; simp
        · have hr : a ∈ rb := (List.mem_cons.mp hmem).resolve_left (fun e => hba e.symm)
          have := ihb hr
          simp only [List.erase_cons, show (b == a) = false by simp [hba], Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons, this]
          omega
    have hl2 := hsum_er l2 ha2
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_posSets_eq_sum_occ {m : Nat} {R : List (Vtx m)}
    {cs : List (List (Vtx m))}
    (hsub : ∀ C ∈ cs, ∀ v ∈ C, v ∈ R)
    (hclo : ∀ C ∈ cs, ∀ u ∈ C, ∀ v ∈ R, Hadj m u v → v ∈ C)
    (hcov : ∀ v ∈ R, ∃ C ∈ cs, v ∈ C)
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ v ∈ C₁, v ∉ C₂))
    (g : Bool × Fin m → Int) :
    (cs.map (fun C => ((posSet C).map g).sum)).sum =
      (((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map g).sum := by
  have hps_disj : cs.Pairwise (fun C₁ C₂ => ∀ p ∈ posSet C₁, p ∉ posSet C₂) :=
    hpw.imp_of_mem (fun {C₁ C₂} hC₁ hC₂ hdisj p hp1 hp2 => by
      obtain ⟨x, hx⟩ := (mem_posSet_iff C₁ p).mp hp1
      obtain ⟨y, hy⟩ := (mem_posSet_iff C₂ p).mp hp2
      by_cases hxy : x = y
      · exact hdisj _ hx (hxy ▸ hy)
      · exact hdisj _ (hclo C₁ hC₁ _ hx _ (hsub C₂ hC₂ _ hy) (Or.inl ⟨rfl, rfl, hxy⟩)) hy)
  have hmem_occ : ∀ p : Bool × Fin m, p ∈ (allPos m).filter (fun p => decide (0 < posD R p.1 p.2)) ↔
      ∃ C ∈ cs, p ∈ posSet C := by
    intro p; simp only [List.mem_filter, mem_allPos, true_and, decide_eq_true_eq]
    constructor
    · intro hpos
      cases hp : posPal R p.1 p.2 with
      | nil => simp [posD, hp] at hpos
      | cons x _ =>
        obtain ⟨C, hC, hxC⟩ := hcov _ ((mem_posPal_iff R p.1 p.2 x).mp (by rw [hp]; simp))
        exact ⟨C, hC, (mem_posSet_iff C p).mpr ⟨x, hxC⟩⟩
    · rintro ⟨C, hC, hpC⟩
      obtain ⟨x, hxC⟩ := (mem_posSet_iff C p).mp hpC
      exact List.length_pos_of_mem ((mem_posPal_iff R p.1 p.2 x).mpr (hsub C hC _ hxC))
  have hflat_eq : ∀ (ds : List (List (Vtx m))) (xs : List (Bool × Fin m)),
      xs.Nodup →
      ds.Pairwise (fun C₁ C₂ => ∀ p ∈ posSet C₁, p ∉ posSet C₂) →
      (∀ C ∈ ds, ∀ p ∈ posSet C, p ∈ xs) →
      (∀ p ∈ xs, ∃ C ∈ ds, p ∈ posSet C) →
      (ds.map (fun C => ((posSet C).map g).sum)).sum = (xs.map g).sum := by
    intro ds; induction ds with
    | nil =>
      intro xs _ _ _ hcov'
      cases xs with
      | nil => rfl
      | cons a _ => obtain ⟨_, h, _⟩ := hcov' a (by simp); simp at h
    | cons C rest ih =>
      intro xs hxn hdp hsub' hcov'
      rw [List.pairwise_cons] at hdp
      let xs' := xs.filter (fun p => decide (p ∉ posSet C))
      have hsplit := int_sum_filter_split xs (fun p => decide (p ∈ posSet C)) g
      have hpart1 : ((xs.filter (fun p => decide (p ∈ posSet C))).map g).sum = ((posSet C).map g).sum :=
        int_sum_perm_eq g (hxn.filter _) (posSet_nodup C) (fun p => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hsub' C (by simp) p h, h⟩⟩)
      have hpart2 : xs.filter (fun p => !decide (p ∈ posSet C)) = xs' := by
        apply List.filter_congr; intro p _; by_cases hp : p ∈ posSet C <;> simp [hp]
      have hrest := ih xs' (hxn.filter _) hdp.2
        (fun D hD p hp => List.mem_filter.mpr ⟨hsub' D (by simp [hD]) p hp,
          decide_eq_true (fun hpC => hdp.1 D hD p hpC hp)⟩)
        (fun p hp => by
          have hm := List.mem_filter.mp hp
          obtain ⟨D, hD, hpD⟩ := hcov' p hm.1
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact False.elim ((decide_eq_true_eq.mp hm.2) hpD)
          · exact ⟨D, hD', hpD⟩)
      simp only [List.map_cons, List.sum_cons]
      rw [hsplit, hpart1, hpart2, hrest]
  exact hflat_eq cs _ ((allPos_nodup m).filter _) hps_disj
    (fun C hC p hp => (hmem_occ p).mpr ⟨C, hC, hp⟩)
    (fun p hp => (hmem_occ p).mp hp)

theorem pairwise_eq_of_mem {α : Type} {cs : List (List α)}
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂))
    {C₁ C₂ : List α} (h1 : C₁ ∈ cs) (h2 : C₂ ∈ cs) {x : α} (hx1 : x ∈ C₁) (hx2 : x ∈ C₂) :
    C₁ = C₂ :=
  Classical.byContradiction (fun hne => by
    obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp h1
    obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp h2
    by_cases hlt : i1.val < i2.val
    · exact List.pairwise_iff_getElem.mp hpw i1.val i2.val i1.isLt i2.isLt hlt x
        (by rw [show cs[i1.val]'i1.isLt = C₁ from hi1]; exact hx1)
        (by rw [show cs[i2.val]'i2.isLt = C₂ from hi2]; exact hx2)
    · have hgt : i2.val < i1.val := Classical.byContradiction (fun hge =>
        hne (by rw [← hi1, ← hi2]; exact congrArg cs.get (Fin.ext (by omega))))
      exact List.pairwise_iff_getElem.mp hpw i2.val i1.val i2.isLt i1.isLt hgt x
        (by rw [show cs[i2.val]'i2.isLt = C₂ from hi2]; exact hx2)
        (by rw [show cs[i1.val]'i1.isLt = C₁ from hi1]; exact hx1))

/-! ## Component basic bounds (`|S| >= m`, `c <= 2m - 1`, `<= 10` marked) -/

theorem S_len_ge_m {m : Nat} (_hm : 3 ≤ m) {S : List (Vtx m)} (hSn : S.Nodup)
    {c : Nat} (hc2 : 2 ≤ c) (ha : AtLeastG (Hadj m) S c) : m ≤ S.length := by
  let _ := hSn
  apply Classical.byContradiction; intro hlt
  have hSlt : S.length < m := by omega
  let R := (allVtx m).filter (fun v => decide (v ∉ S))
  have hnotS : ∀ v, v ∉ S ↔ v ∈ R := fun v => by simp [R, mem_allVtx]
  have hex_intact : ∃ i : Fin m, ∀ x : Z5, (false, i, x) ∈ R := Classical.byContradiction (fun hno => by
    have hpick : ∀ i : Fin m, ∃ x : Z5, (false, i, x) ∈ S := fun i =>
      Classical.byContradiction (fun hnx => hno ⟨i, fun x => (hnotS _).mp (fun hs => hnx ⟨x, hs⟩)⟩)
    let f : Fin m → Vtx m := fun i => (false, i, Classical.choose (hpick i))
    have hnd : ((List.finRange m).map f).Nodup :=
      nodup_map_inj (List.nodup_finRange m) (fun _ _ h => by simpa using congrArg (fun t : Vtx m => t.2.1) h)
    have hle := nodup_len_le_of_subset (ys := S) hnd (fun v hv => by
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩; exact Classical.choose_spec (hpick i))
    rw [List.length_map, List.length_finRange] at hle; omega)
  have hex_col : ∀ (s : Bool) (x : Z5), ∃ j : Fin m, (s, j, x) ∈ R := fun s x =>
    Classical.byContradiction (fun hno => by
      have hnd : ((List.finRange m).map (fun j => (s, j, x))).Nodup :=
        nodup_map_inj (List.nodup_finRange m) (fun _ _ h => by simpa using congrArg (fun t : Vtx m => t.2.1) h)
      have hle := nodup_len_le_of_subset (ys := S) hnd (fun v hv => by
        rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
        exact Classical.byContradiction (fun hs => hno ⟨j, (hnotS _).mp hs⟩))
      rw [List.length_map, List.length_finRange] at hle; omega)
  obtain ⟨i0, hi0⟩ := hex_intact
  have hreach0 : ∀ v : Vtx m, v ∈ R → ReachG (Hadj m) S v (false, i0, 0) := by
    rintro ⟨s, j, x⟩ hv
    have hvS : (s, j, x) ∉ S := (hnotS _).mpr hv
    have hto_x : ReachG (Hadj m) S (s, j, x) (false, i0, x) := by
      cases s
      · obtain ⟨j', hj'⟩ := hex_col true x
        exact .step (.step (.refl hvS) (show Hadj m (false, j, x) (true, j', x) from Or.inr (Or.inl ⟨by simp, rfl⟩)) ((hnotS _).mpr hj'))
          (show Hadj m (true, j', x) (false, i0, x) from Or.inr (Or.inl ⟨by simp, rfl⟩)) ((hnotS _).mpr (hi0 x))
      · exact .step (.refl hvS) (show Hadj m (true, j, x) (false, i0, x) from Or.inr (Or.inl ⟨by simp, rfl⟩)) ((hnotS _).mpr (hi0 x))
    by_cases hx0 : x = 0
    · subst hx0; exact hto_x
    · exact .step hto_x (Or.inl ⟨rfl, rfl, hx0⟩) ((hnotS _).mpr (hi0 0))
  obtain ⟨r, hr, hsep⟩ := ha
  have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this
  exact hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
    ((hreach0 _ ((hnotS _).mp (hr ⟨0, by omega⟩))).trans
      ((hreach0 _ ((hnotS _).mp (hr ⟨1, by omega⟩))).rev (simple_H m)))

theorem c_le_2m_sub_1 {m : Nat} (hm : 3 ≤ m) (hodd : m % 2 = 1)
    {S : List (Vtx m)} {c : Nat} (ha : AtLeastG (Hadj m) S c) : c ≤ 2 * m - 1 := by
  let R := (allVtx m).filter (fun v => decide (v ∉ S))
  have hRn : R.Nodup := (allVtx_nodup m).filter _
  have hnotS : ∀ v, v ∉ S ↔ v ∈ R := fun v => by simp [R, mem_allVtx]
  let cs := allComps (HadjBool m) R
  have hc_le : c ≤ cs.length := atLeast_le_comps_exact (simple_H m) hRn (HadjBool_iff m) hnotS ha
  obtain ⟨hne, _, hsub, _, hclo, hcov, hpw, _⟩ := allComps_spec (simple_H m) hRn (HadjBool_iff m)
  apply Classical.byContradiction; intro hgt
  have hcs_ge : 2 * m ≤ cs.length := by omega
  have hsum_1 : (cs.map (fun C => ((posSet C).map (fun _ => (1 : Int))).sum)).sum =
      (((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).map (fun _ => (1 : Int))).sum :=
    sum_posSets_eq_sum_occ hsub hclo hcov hpw (fun _ => 1)
  have hle_occ : ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).length ≤ 2 * m := by
    have := List.length_filter_le (fun p => decide (0 < posD R p.1 p.2)) (allPos m)
    rwa [allPos_length m] at this
  have hge_cs : ∀ ds : List (List (Vtx m)), (∀ C ∈ ds, C ≠ []) →
      (ds.length : Int) ≤ (ds.map (fun C => ((posSet C).map (fun _ => (1 : Int))).sum)).sum := by
    intro ds; induction ds with
    | nil => intro _; simp
    | cons C rest ih =>
      intro hne'; obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hne' C (by simp))
      have hpos : 1 ≤ (posSet C).length := List.length_pos_of_mem ((mem_posSet_iff C (v.1, v.2.1)).mpr ⟨v.2.2, hv⟩)
      have hc := int_sum_map_const (posSet C) 1
      have hih := ih (fun D hD => hne' D (by simp [hD]))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one]; omega
  have h1_occ := int_sum_map_const ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))) 1
  have hcs_le : cs.length ≤ 2 * m := by have := hge_cs cs hne; rw [hsum_1, h1_occ] at this; omega
  have hcs_eq : cs.length = 2 * m := by omega
  have hlen_occ : ((allPos m).filter (fun p => decide (0 < posD R p.1 p.2))).length = 2 * m := by
    have := hge_cs cs hne; rw [hsum_1, h1_occ] at this; omega
  have hall_occ : ∀ p : Bool × Fin m, ∃ C ∈ cs, p ∈ posSet C := fun p => by
    have hmem : p ∈ (allPos m).filter (fun p => decide (0 < posD R p.1 p.2)) := Classical.byContradiction (fun hpn => by
      have hle := nodup_len_le_of_subset (ys := allPos m) (List.nodup_cons.mpr ⟨hpn, (allPos_nodup m).filter _⟩)
        (fun q hq => mem_allPos q)
      have hle' := nodup_len_le_of_subset (ys := allPos m) (List.nodup_cons.mpr ⟨hpn, (allPos_nodup m).filter _⟩)
        (fun _ _ => mem_allPos _)
      simp only [List.length_cons, hlen_occ, allPos_length m] at hle'; omega)
    have hpos : 0 < posD R p.1 p.2 := decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
    cases hp : posPal R p.1 p.2 with
    | nil => simp [posD, hp] at hpos
    | cons x _ =>
      obtain ⟨C, hC, hxC⟩ := hcov (p.1, p.2, x) ((mem_posPal_iff R p.1 p.2 x).mp (by rw [hp]; simp))
      exact ⟨C, hC, (mem_posSet_iff C p).mpr ⟨x, hxC⟩⟩
  have hpick_col : ∀ p : Bool × Fin m, ∃ x : Z5, (p.1, p.2, x) ∈ R := fun p => by
    obtain ⟨C, hC, hpC⟩ := hall_occ p
    obtain ⟨x, hxC⟩ := (mem_posSet_iff C p).mp hpC
    exact ⟨x, hsub C hC _ hxC⟩
  let col : Bool → Fin m → Z5 := fun s i => Classical.choose (hpick_col (s, i))
  have hcolR : ∀ s i, (s, i, col s i) ∈ R := fun s i => Classical.choose_spec (hpick_col (s, i))
  have hall_single : ∀ C ∈ cs, (posSet C).length = 1 := fun C hC =>
    Classical.byContradiction (fun hne1 => by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C (hne C hC)
      have hpos : 1 ≤ (posSet C).length := List.length_pos_of_mem ((mem_posSet_iff C (v.1, v.2.1)).mpr ⟨v.2.2, hv⟩)
      have h2 : 2 ≤ (posSet C).length := by omega
      have hge_c1 : (cs.length : Int) + 1 ≤ (cs.map (fun D => ((posSet D).map (fun _ => (1 : Int))).sum)).sum := by
        have haux : ∀ ds : List (List (Vtx m)), (∀ D ∈ ds, D ≠ []) →
            (ds.length : Int) + (if C ∈ ds then 1 else 0) ≤
            (ds.map (fun D => ((posSet D).map (fun _ => (1 : Int))).sum)).sum := by
          intro ds; induction ds with
          | nil => intro _; simp
          | cons D rest ih =>
            intro hne'; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil D (hne' D (by simp))
            have hpD : 1 ≤ (posSet D).length := List.length_pos_of_mem ((mem_posSet_iff D (w.1, w.2.1)).mpr ⟨w.2.2, hw⟩)
            have hc := int_sum_map_const (posSet D) 1
            have hih := ih (fun E hE => hne' E (by simp [hE]))
            simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one]
            by_cases hDC : D = C
            · subst hDC; simp only [List.mem_cons, true_or, ↓reduceIte]; omega
            · by_cases hm : C ∈ rest
              · simp only [List.mem_cons, Ne.symm hDC, hm, or_true, ↓reduceIte] at hih ⊢; omega
              · simp only [List.mem_cons, Ne.symm hDC, hm, or_false, ↓reduceIte] at hih ⊢; omega
        have := haux cs hne; rwa [ite_eq_left hC] at this
      omega)
  have hdiff_pos_diff_comp : ∀ p q : Bool × Fin m, p ≠ q → ∀ C ∈ cs, p ∈ posSet C → q ∉ posSet C := by
    intro p q hpq C hC hp hq
    have h1 := hall_single C hC
    have hnd2 : ([p, q] : List (Bool × Fin m)).Nodup := by simp [hpq]
    have hle := nodup_len_le_of_subset (ys := posSet C) hnd2 (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
    simp at hle; omega
  have hdisj_AB : ∀ i j : Fin m, col false i ≠ col true j := by
    intro i j heq
    obtain ⟨C, hC, hiC⟩ := hcov _ (hcolR false i)
    have hjC : (true, j, col true j) ∈ C := hclo C hC _ hiC _ (hcolR true j) (Or.inr (Or.inl ⟨by simp, heq⟩))
    exact hdiff_pos_diff_comp (false, i) (true, j) (fun e => by cases congrArg Prod.fst e) C hC
      ((mem_posSet_iff C _).mpr ⟨_, hiC⟩) ((mem_posSet_iff C _).mpr ⟨_, hjC⟩)
  have hprop : ∀ s : Bool, ∀ i : Fin m, col s i ≠ col s (nextPos (by omega) i) := by
    intro s i heq
    obtain ⟨C, hC, hiC⟩ := hcov _ (hcolR s i)
    have hjC : (s, nextPos (by omega) i, col s (nextPos (by omega) i)) ∈ C :=
      hclo C hC _ hiC _ (hcolR s _) (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (fwdDist_prev_next (by omega) i).2, heq⟩)))
    exact hdiff_pos_diff_comp (s, i) (s, nextPos (by omega) i)
      (fun e => next_ne_self hm i (congrArg Prod.snd e).symm) C hC
      ((mem_posSet_iff C _).mpr ⟨_, hiC⟩) ((mem_posSet_iff C _).mpr ⟨_, hjC⟩)
  let cA := (List.finRange 5).filter (fun x => (List.finRange m).any (fun i => col false i == x))
  let cB := (List.finRange 5).filter (fun x => (List.finRange m).any (fun i => col true i == x))
  have hcard_ge3 : ∀ s : Bool, 3 ≤ ((List.finRange 5).filter (fun x => (List.finRange m).any (fun i => col s i == x))).length := fun s => by
    apply Classical.byContradiction; intro hlt
    let L := (List.finRange 5).filter (fun x => (List.finRange m).any (fun i => col s i == x))
    have hmem : ∀ i : Fin m, col s i ∈ L := fun i =>
      List.mem_filter.mpr ⟨List.mem_finRange _, List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp⟩⟩
    cases hL : L with
    | nil => have := hmem ⟨0, by omega⟩; rw [hL] at this; simp at this
    | cons c1 r1 =>
      cases r1 with
      | nil =>
        exact odd_cycle_needs_three_colors hm hodd (col s) (hprop s)
          ⟨c1, c1, fun i => Or.inl (by have := hmem i; rw [hL] at this; simpa using this)⟩
      | cons c2 r2 =>
        cases r2 with
        | nil =>
          exact odd_cycle_needs_three_colors hm hodd (col s) (hprop s)
            ⟨c1, c2, fun i => by have := hmem i; rw [hL] at this; simpa using this⟩
        | cons _ _ =>
          have hlt' : L.length < 3 := Nat.lt_of_not_ge hlt
          rw [hL] at hlt'; simp at hlt'; omega
  have hsum_le5 : cA.length + cB.length ≤ 5 := by
    have hnd : (cA ++ cB).Nodup := List.nodup_append.mpr ⟨(List.nodup_finRange 5).filter _, (List.nodup_finRange 5).filter _, fun x hx y hy heq => by
      subst heq
      rcases List.any_eq_true.mp (List.mem_filter.mp hx).2 with ⟨i, _, hi⟩
      rcases List.any_eq_true.mp (List.mem_filter.mp hy).2 with ⟨j, _, hj⟩
      exact hdisj_AB i j ((beq_iff_eq.mp hi).trans (beq_iff_eq.mp hj).symm)⟩
    have hle := nodup_len_le_of_subset hnd (fun x _ => List.mem_finRange x)
    rw [List.length_append, List.length_finRange] at hle; exact hle
  have h3A : 3 ≤ cA.length := hcard_ge3 false
  have h3B : 3 ≤ cB.length := hcard_ge3 true
  omega

theorem marked_count_le_10 {m : Nat} (hodd : m % 2 = 1) {R : List (Vtx m)} (hRn : R.Nodup) :
    ((allComps (HadjBool m) R).filter (fun C => isMarked R C)).length ≤ 10 := by
  let cs := allComps (HadjBool m) R
  obtain ⟨hne, _, hsub, _, hclo, _, hpw, _⟩ := allComps_spec (simple_H m) hRn (HadjBool_iff m)
  let ms := cs.filter (fun C => isMarked R C)
  have hpick : ∀ C : List (Vtx m), C ∈ ms → ∃ p : Bool × Z5,
      ∃ i : Fin m, (p.1, i, p.2) ∈ C ∧ (p.1, i, p.2 + 2) ∈ R := by
    intro C hC
    have hCm : C ∈ cs := (List.mem_filter.mp hC).1
    rcases List.any_eq_true.mp (List.mem_filter.mp hC).2 with ⟨⟨s, i⟩, hpos, hcon⟩
    obtain ⟨x, hxR, hx2R⟩ := decide_eq_true_eq.mp hcon
    obtain ⟨y, hyC⟩ := (mem_posSet_iff C (s, i)).mp hpos
    have hxC : (s, i, x) ∈ C := by
      by_cases hxy : y = x
      · rwa [← hxy]
      · exact hclo C hCm _ hyC _ ((mem_posPal_iff R s i x).mp hxR) (Or.inl ⟨rfl, rfl, hxy⟩)
    exact ⟨(s, x), i, hxC, (mem_posPal_iff R s i (x + 2)).mp hx2R⟩
  have hms_nd : ms.Nodup :=
    (hpw.imp_of_mem (fun {C₁ C₂} hC₁ _ hdisj heq => by
      subst heq; obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C₁ (hne C₁ hC₁); exact hdisj v hv hv)).filter _
  let pairs := ([false, true]).flatMap (fun s => (List.finRange 5).map (fun x => (s, x)))
  have hpairs_len : pairs.length = 10 := by decide
  let f : Fin ms.length → Bool × Z5 := fun idx =>
    Classical.choose (hpick (ms.get idx) (List.get_mem ms idx))
  have hinj : ∀ a b : Fin ms.length, f a = f b → a = b := by
    intro a b heq
    apply Classical.byContradiction; intro hne'
    have hA := Classical.choose_spec (hpick (ms.get a) (List.get_mem ms a))
    have hB := Classical.choose_spec (hpick (ms.get b) (List.get_mem ms b))
    obtain ⟨i, hiC, hi2R⟩ := hA
    obtain ⟨j, hjC, hj2R⟩ := hB
    let pa := f a
    change (pa.1, i, pa.2) ∈ ms.get a at hiC
    change (pa.1, i, pa.2 + 2) ∈ R at hi2R
    have hfb : f b = pa := heq.symm
    change ((f b).1, j, (f b).2) ∈ ms.get b at hjC
    change ((f b).1, j, (f b).2 + 2) ∈ R at hj2R
    rw [hfb] at hjC hj2R
    have hCa : ms.get a ∈ cs := (List.mem_filter.mp (List.get_mem ms a)).1
    have hCb : ms.get b ∈ cs := (List.mem_filter.mp (List.get_mem ms b)).1
    have hmeet : ∃ v ∈ ms.get a, v ∈ ms.get b := by
      by_cases hij : i = j
      · subst hij; exact ⟨(pa.1, i, pa.2), hiC, hjC⟩
      · cases hs : pa.1
        · rw [hs] at hiC hi2R hjC hj2R
          by_cases hpar : fwdDist m i j % 2 = 1
          · exact ⟨_, hclo _ hCa _ hiC _ hj2R (Or.inr (Or.inr (Or.inr ⟨rfl, hij, Or.inl ⟨hpar, rfl⟩⟩))),
              hclo _ hCb _ hjC _ hj2R (Or.inl ⟨rfl, rfl, z5_ne_add2 pa.2⟩)⟩
          · have hpar' : fwdDist m j i % 2 = 1 := by have := fwdDist_add_symm hij; omega
            exact ⟨_, hclo _ hCa _ hiC _ hi2R (Or.inl ⟨rfl, rfl, z5_ne_add2 pa.2⟩),
              hclo _ hCb _ hjC _ hi2R (Or.inr (Or.inr (Or.inr ⟨rfl, Ne.symm hij, Or.inl ⟨hpar', rfl⟩⟩)))⟩
        · rw [hs] at hiC hi2R hjC hj2R
          by_cases hpar : fwdDist m i j % 2 = 1
          · have hi2C := hclo _ hCa _ hiC _ hi2R (Or.inl ⟨rfl, rfl, z5_ne_add2 pa.2⟩)
            exact ⟨_, hclo _ hCa _ hi2C _ (hsub _ hCb _ hjC) (Or.inr (Or.inr (Or.inr ⟨rfl, hij, Or.inl ⟨hpar, by simp [shift3, z5_add2_sub2]⟩⟩))), hjC⟩
          · have hpar' : fwdDist m j i % 2 = 1 := by have := fwdDist_add_symm hij; omega
            have hj2C := hclo _ hCb _ hjC _ hj2R (Or.inl ⟨rfl, rfl, z5_ne_add2 pa.2⟩)
            exact ⟨_, hiC, hclo _ hCb _ hj2C _ (hsub _ hCa _ hiC) (Or.inr (Or.inr (Or.inr ⟨rfl, Ne.symm hij, Or.inl ⟨hpar', by simp [shift3, z5_add2_sub2]⟩⟩)))⟩
    obtain ⟨v, hva, hvb⟩ := hmeet
    exact hne' (nodup_get_eq hms_nd (pairwise_eq_of_mem hpw hCa hCb hva hvb))
  have hnd : ((List.finRange ms.length).map f).Nodup := nodup_map_inj (List.nodup_finRange _) hinj
  have hle := nodup_len_le_of_subset (ys := pairs) hnd (fun p _ => by
    rcases p with ⟨s, x⟩
    exact List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩⟩)
  rw [List.length_map, List.length_finRange, hpairs_len] at hle
  exact hle

end FixedFour
