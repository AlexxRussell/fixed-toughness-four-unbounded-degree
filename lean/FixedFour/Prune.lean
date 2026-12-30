module
public import FixedFour.Cut

/-! Exact toughness 4 for `J_m = H_m - U`, deterministic lexicographic edge pruning
    to a minimally 4-tough spanning subgraph `F_m` with minimum degree at least `m - 3`,
    and the negative answer to Hasanvand's Problem 4.2 at toughness 4. -/
@[expose] public section
namespace FixedFour

/-! ## Exact toughness 4 for `J_m = H_m - U` -/

theorem J_tough_4 {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    ToughG (Jadj (m := m) (by omega)) 4 1 := by
  have hm3 : 3 ≤ m := by omega
  intro X hXn c hc2 ⟨r, hr, hsep⟩
  let S : List (Vtx m) := Ulist m hm3 ++ X.map Subtype.val
  have hSn : S.Nodup := by
    rw [List.nodup_append]
    refine ⟨Ulist_nodup hm3, nodup_map_inj hXn (fun _ _ h => Subtype.ext h), ?_⟩
    intro u hu v hv heq; subst heq
    rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
    exact w.property hu
  have hSlen : S.length = 3 + X.length := by
    have hU : (Ulist m hm3).length = 3 := rfl
    change (Ulist m hm3 ++ X.map Subtype.val).length = 3 + X.length
    rw [List.length_append, hU, List.length_map]
  have haH : AtLeastG (Hadj m) S c := by
    refine ⟨fun i => (r i).val, ?_, ?_⟩
    · intro i hm'
      rcases List.mem_append.mp hm' with h1 | h2
      · exact (r i).property h1
      · rcases List.mem_map.mp h2 with ⟨w, hw, heq⟩
        exact hr i (Subtype.ext heq ▸ hw)
    · intro i j hij hrH
      have hback : ∀ a b : Vtx m, ReachG (Hadj m) S a b →
          ∀ (haU : a ∉ Ulist m hm3) (hbU : b ∉ Ulist m hm3),
            ReachG (Jadj hm3) X ⟨a, haU⟩ ⟨b, hbU⟩ := by
        intro a b hrr; induction hrr with
        | refl ha =>
          intro haU hbU
          have : haU = hbU := rfl
          exact .refl (fun hm' => ha (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨⟨_, haU⟩, hm', rfl⟩))))
        | @step w z h1 he hz ih =>
          intro haU hbU
          have hwU : w ∉ Ulist m hm3 := fun h => h1.live.2 (List.mem_append.mpr (.inl h))
          exact .step (ih haU hwU) he (fun hm' => hz (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨⟨z, hbU⟩, hm', rfl⟩))))
      exact hsep i j hij (hback _ _ hrH (r i).property (r j).property)
  have hbd := H_cut_lower_bound hm hodd S hSn c hc2 haH
  omega

theorem J_attained_4 {m : Nat} (hm : 5 ≤ m) (hodd : m % 2 = 1) :
    AttainedG (Jadj (m := m) (by omega)) 4 1 := by
  have hm3 : 3 ≤ m := by omega
  let S0J_raw := (S0 m).filter (fun v => decide (v ∉ Ulist m hm3))
  let S0J : List (JVtx m hm3) := liftSub S0J_raw (fun _ hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
  have hS0Jn : S0J.Nodup := liftSub_nodup _ _ ((S0_nodup m).filter _)
  have hS0J_len : S0J.length = 8 * m - 4 := by
    rw [liftSub_length]
    have h1 := filter_len_add (xs := S0 m) (fun v => decide (v ∈ Ulist m hm3))
    have h2 : (S0 m).filter (fun v => !decide (v ∈ Ulist m hm3)) = S0J_raw := by
      apply List.filter_congr; intro v _; by_cases hv : v ∈ Ulist m hm3 <;> simp [hv]
    have h3 : ((S0 m).filter (fun v => decide (v ∈ Ulist m hm3))).length = 3 := by
      have heq : _ = (Ulist m hm3).length := Nat.le_antisymm
        (nodup_len_le_of_subset ((S0_nodup m).filter _) (fun v hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2))
        (nodup_len_le_of_subset (Ulist_nodup hm3) (fun v hv => List.mem_filter.mpr ⟨Ulist_sub_S0 hm3 v hv, decide_eq_true hv⟩))
      simp only [Ulist, List.length_cons, List.length_nil] at heq; exact heq
    rw [h2, h3, S0_length hm3 hodd] at h1; omega
  obtain ⟨r, hr, hsep⟩ := S0_atLeast hm hodd
  have hrU : ∀ i : Fin (2 * m - 1), r i ∉ Ulist m hm3 := fun i h => hr i (Ulist_sub_S0 hm3 _ h)
  have haJ : AtLeastG (Jadj hm3) S0J (2 * m - 1) := by
    refine ⟨fun i => ⟨r i, hrU i⟩, ?_, ?_⟩
    · intro i hm'
      have hraw : r i ∈ S0J_raw := (mem_liftSub_iff S0J_raw _ _).mp hm'
      exact hr i (List.mem_filter.mp hraw).1
    · intro i j hij hrJ
      have hfwd : ∀ a b : JVtx m hm3, ReachG (Jadj hm3) S0J a b → ReachG (Hadj m) (S0 m) a.val b.val := by
        intro a b hrr; induction hrr with
        | refl ha =>
          refine .refl (fun hm' => ha ?_)
          rw [mem_liftSub_iff]; exact List.mem_filter.mpr ⟨hm', decide_eq_true a.property⟩
        | @step w z _ he hz ih =>
          refine .step ih he (fun hm' => hz ?_)
          rw [mem_liftSub_iff]; exact List.mem_filter.mpr ⟨hm', decide_eq_true z.property⟩
      exact hsep i j hij (hfwd _ _ hrJ)
  exact ⟨S0J, hS0Jn, 2 * m - 1, by omega, haJ, by omega⟩

theorem J_exact_tough_4 {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    ToughG (Jadj (m := m) (by omega)) 4 1 ∧ AttainedG (Jadj (m := m) (by omega)) 4 1 :=
  ⟨J_tough_4 hm hodd, J_attained_4 (by omega) hodd⟩

/-! ## Deterministic lexicographic edge pruning to `F_m` -/

/-- Lexicographic key `(side, pos, color)` matching `fixed-four.md` Section 3. -/
def vtxKey {m : Nat} (v : Vtx m) : Nat :=
  (if v.1 then 1 else 0) * (5 * m) + v.2.1.val * 5 + v.2.2.val

theorem vtxKey_inj {m : Nat} {u v : Vtx m} (h : vtxKey u = vtxKey v) : u = v := by
  rcases u with ⟨su, iu, xu⟩; rcases v with ⟨sv, iv, xv⟩
  unfold vtxKey at h
  have h1 : iu.val * 5 + xu.val < 5 * m := by have := iu.isLt; have := xu.isLt; omega
  have h2 : iv.val * 5 + xv.val < 5 * m := by have := iv.isLt; have := xv.isLt; omega
  cases su <;> cases sv <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add] at h
  · have hi : iu.val = iv.val := by have := xu.isLt; have := xv.isLt; omega
    have hx : xu.val = xv.val := by omega
    exact Prod.ext rfl (Prod.ext (Fin.ext hi) (Fin.ext hx))
  · omega
  · omega
  · have hi : iu.val = iv.val := by have := xu.isLt; have := xv.isLt; omega
    have hx : xu.val = xv.val := by omega
    exact Prod.ext rfl (Prod.ext (Fin.ext hi) (Fin.ext hx))

/-- All undirected non-self pairs `(u, v)` in `J_m` with `vtxKey u < vtxKey v`, sorted
    in lexicographic order by `(vtxKey u, vtxKey v)`. -/
def allJEdges (m : Nat) (hm : 3 ≤ m) : List (JVtx m hm × JVtx m hm) :=
  ((Jlist m hm).flatMap (fun u =>
    (Jlist m hm).filterMap (fun v =>
      if vtxKey u.val < vtxKey v.val ∧ HadjBool m u.val v.val then some (u, v) else none))).mergeSort
    (fun e1 e2 => decide (vtxKey e1.1.val < vtxKey e2.1.val ∨
      (vtxKey e1.1.val = vtxKey e2.1.val ∧ vtxKey e1.2.val ≤ vtxKey e2.2.val)))

theorem mem_allJEdges_iff {m : Nat} (hm : 3 ≤ m) (e : JVtx m hm × JVtx m hm) :
    e ∈ allJEdges m hm ↔ vtxKey e.1.val < vtxKey e.2.val ∧ Jadj hm e.1 e.2 := by
  unfold allJEdges
  rw [List.mem_mergeSort, List.mem_flatMap]
  constructor
  · rintro ⟨u, _, h⟩
    rcases List.mem_filterMap.mp h with ⟨v, _, hv⟩
    by_cases hc : vtxKey u.val < vtxKey v.val ∧ HadjBool m u.val v.val = true
    · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      exact ⟨hc.1, (HadjBool_iff m u.val v.val).mp hc.2⟩
    · simp only [hc, ↓reduceIte] at hv; cases hv
  · rintro ⟨hlt, hadj⟩
    refine ⟨e.1, mem_Jlist hm e.1, List.mem_filterMap.mpr ⟨e.2, mem_Jlist hm e.2, ?_⟩⟩
    have hc : vtxKey e.1.val < vtxKey e.2.val ∧ HadjBool m e.1.val e.2.val = true :=
      ⟨hlt, (HadjBool_iff m e.1.val e.2.val).mpr hadj⟩
    simp [hc]

/-- Generic finite edge-pruning pass preserving 4-toughness. -/
noncomputable def pruneEdges {α : Type} (G : α → α → Prop) : List (α × α) → (α → α → Prop)
  | [] => G
  | e :: rest =>
    letI : Decidable (ToughG (delEdgeG G e.1 e.2) 4 1) := Classical.propDecidable _
    if ToughG (delEdgeG G e.1 e.2) 4 1 then
      pruneEdges (delEdgeG G e.1 e.2) rest
    else
      pruneEdges G rest

theorem pruneEdges_sub {α : Type} (G : α → α → Prop) (es : List (α × α)) :
    ∀ u v, pruneEdges G es u v → G u v := by
  induction es generalizing G with
  | nil => intro u v h; exact h
  | cons e rest ih =>
    intro u v h; unfold pruneEdges at h
    by_cases ht : ToughG (delEdgeG G e.1 e.2) 4 1
    · simp only [ht, ↓reduceIte] at h; exact (ih (delEdgeG G e.1 e.2) u v h).1
    · simp only [ht, ↓reduceIte] at h; exact ih G u v h

theorem pruneEdges_simple {α : Type} {G : α → α → Prop} (hs : SimpleG G) (es : List (α × α)) :
    SimpleG (pruneEdges G es) := by
  induction es generalizing G with
  | nil => exact hs
  | cons e rest ih =>
    unfold pruneEdges
    by_cases ht : ToughG (delEdgeG G e.1 e.2) 4 1
    · simp only [ht, ↓reduceIte]
      exact ih ⟨fun v h => hs.1 v h.1, fun u v h => ⟨hs.2 u v h.1, fun d => h.2 (d.elim (fun z => Or.inr ⟨z.2, z.1⟩) (fun z => Or.inl ⟨z.2, z.1⟩))⟩⟩
    · simp only [ht, ↓reduceIte]; exact ih hs

theorem pruneEdges_tough {α : Type} {G : α → α → Prop} (ht0 : ToughG G 4 1) (es : List (α × α)) :
    ToughG (pruneEdges G es) 4 1 := by
  induction es generalizing G with
  | nil => exact ht0
  | cons e rest ih =>
    unfold pruneEdges
    by_cases ht : ToughG (delEdgeG G e.1 e.2) 4 1
    · simp only [ht, ↓reduceIte]; exact ih ht
    · simp only [ht, ↓reduceIte]; exact ih ht0

theorem pruneEdges_critical {α : Type} (G : α → α → Prop) (es : List (α × α)) :
    ∀ u v, (∃ e ∈ es, (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)) →
      pruneEdges G es u v → ¬ ToughG (delEdgeG (pruneEdges G es) u v) 4 1 := by
  induction es generalizing G with
  | nil => intro _ _ ⟨_, h, _⟩; simp at h
  | cons e rest ih =>
    intro u v ⟨e', he', huv_eq⟩ hpres htd
    unfold pruneEdges at hpres htd
    by_cases ht : ToughG (delEdgeG G e.1 e.2) 4 1
    · simp only [ht, ↓reduceIte] at hpres htd
      rcases List.mem_cons.mp he' with heq' | hrest
      · subst e'; exact (pruneEdges_sub (delEdgeG G e.1 e.2) rest u v hpres).2 huv_eq
      · exact ih (delEdgeG G e.1 e.2) u v ⟨e', hrest, huv_eq⟩ hpres htd
    · simp only [ht, ↓reduceIte] at hpres htd
      rcases List.mem_cons.mp he' with heq' | hrest
      · subst e'; apply ht
        have hsub : ∀ a b, delEdgeG (pruneEdges G rest) e.1 e.2 a b → delEdgeG G e.1 e.2 a b :=
          fun a b h => ⟨pruneEdges_sub G rest a b h.1, h.2⟩
        have heq_sub : ∀ a b, delEdgeG (pruneEdges G rest) u v a b → delEdgeG (pruneEdges G rest) e.1 e.2 a b := by
          intro a b h; refine ⟨h.1, fun d => h.2 ?_⟩
          rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact d
          · exact d.elim Or.inr Or.inl
        exact htd.mono_super (fun a b h => hsub a b (heq_sub a b h))
      · exact ih G u v ⟨e', hrest, huv_eq⟩ hpres htd

theorem pruneEdges_preserves_indisp {α : Type} (G : α → α → Prop) (es : List (α × α))
    {u v : α} (huv : G u v) (hind : ¬ ToughG (delEdgeG G u v) 4 1) :
    pruneEdges G es u v := by
  induction es generalizing G with
  | nil => exact huv
  | cons e rest ih =>
    unfold pruneEdges
    by_cases ht : ToughG (delEdgeG G e.1 e.2) 4 1
    · simp only [ht, ↓reduceIte]
      have hne_e : ¬ ((u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)) := fun d => by
        apply hind
        have hsub : ∀ a b, delEdgeG G e.1 e.2 a b → delEdgeG G u v a b := by
          intro a b h; refine ⟨h.1, fun d' => h.2 ?_⟩
          rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact d'
          · exact d'.elim Or.inr Or.inl
        exact ht.mono_super hsub
      have hsub_del : ∀ a b, delEdgeG (delEdgeG G e.1 e.2) u v a b → delEdgeG G u v a b :=
        fun a b h => ⟨h.1.1, h.2⟩
      exact ih (delEdgeG G e.1 e.2) ⟨huv, hne_e⟩ (fun htd => hind (htd.mono_super hsub_del))
    · simp only [ht, ↓reduceIte]; exact ih G huv hind

/-- The pruned minimally 4-tough graph `F_m` of `fixed-four.md`. -/
noncomputable def Fm (m : Nat) (hm : 3 ≤ m) : JVtx m hm → JVtx m hm → Prop :=
  pruneEdges (Jadj hm) (allJEdges m hm)

theorem Fm_simple {m : Nat} (hm : 3 ≤ m) : SimpleG (Fm m hm) :=
  pruneEdges_simple (simple_J hm) (allJEdges m hm)

theorem Fm_minimally_tough_4 {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    MinimallyToughG (Fm m (by omega)) 4 1 := by
  have hm3 : 3 ≤ m := by omega
  have htJ := J_tough_4 hm hodd
  have hatJ := J_attained_4 (by omega) hodd
  have hsub := pruneEdges_sub (Jadj hm3) (allJEdges m hm3)
  refine ⟨?_, pruneEdges_tough htJ _, ?_, ?_⟩
  · obtain ⟨a, b, hne, hna⟩ := noncomplete_J hm3
    exact ⟨a, b, hne, fun h => hna (hsub a b h)⟩
  · obtain ⟨X, hXn, k, hk, ha, heq⟩ := hatJ
    exact ⟨X, hXn, k, hk, ha.mono_graph hsub, heq⟩
  · intro u v huv
    have huvJ := hsub u v huv
    have hne : u ≠ v := fun e => by subst e; exact (simple_J hm3).1 u huvJ
    have hkne : vtxKey u.val ≠ vtxKey v.val := fun e => hne (Subtype.ext (vtxKey_inj e))
    have hmem : ∃ e ∈ allJEdges m hm3, (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1) := by
      by_cases hlt : vtxKey u.val < vtxKey v.val
      · exact ⟨(u, v), (mem_allJEdges_iff hm3 (u, v)).mpr ⟨hlt, huvJ⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : vtxKey v.val < vtxKey u.val := by omega
        exact ⟨(v, u), (mem_allJEdges_iff hm3 (v, u)).mpr ⟨hgt, (simple_J hm3).2 u v huvJ⟩, Or.inr ⟨rfl, rfl⟩⟩
    exact pruneEdges_critical (Jadj hm3) (allJEdges m hm3) u v hmem huv

theorem Fm_connected {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    ConnectedG (Fm m (by omega)) := by
  have hm3 : 3 ≤ m := by omega
  have h0U : (false, (⟨0, by omega⟩ : Fin m), (0 : Z5)) ∉ Ulist m hm3 := by
    simp only [Ulist, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> (intro e; have := congrArg (fun t : Vtx m => t.2.2) e; simp at this)
  exact connectedG_of_simple_tough ⟨⟨_, h0U⟩⟩ (Fm_simple hm3) (by omega) (pruneEdges_tough (J_tough_4 hm hodd) _)

theorem Fm_deg_ge {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1) (v : JVtx m (by omega)) :
    ∃ nbrs : List (JVtx m (by omega)), nbrs.Nodup ∧ m - 3 ≤ nbrs.length ∧ ∀ w ∈ nbrs, Fm m (by omega) v w := by
  have hm3 : 3 ≤ m := by omega
  obtain ⟨nbrs, hnn, hlen, hadj⟩ := J_cross_deg_ge hm3 v
  refine ⟨nbrs, hnn, hlen, fun w hw => ?_⟩
  obtain ⟨huv, hne_s, hce⟩ := hadj w hw
  exact pruneEdges_preserves_indisp (Jadj hm3) (allJEdges m hm3) huv
    (cross_edge_indispensable (by omega) hodd ⟨hne_s, hce⟩)

/-- Concrete `Fin n` embedding of `F_m` with `n = 10m - 3`. -/
theorem FmFin_properties {m : Nat} (hm : 301 ≤ m) (hodd : m % 2 = 1) :
    ∃ (G : Rel (10 * m - 3)),
      Simple G ∧ Connected G ∧ Noncomplete G ∧ MinimallyTough G 4 1 ∧ m - 3 ≤ minDeg G := by
  have hm3 : 3 ≤ m := by omega
  let L := Jlist m hm3
  have hLn : L.Nodup := Jlist_nodup hm3
  have hLlen : L.length = 10 * m - 3 := Jlist_length hm3
  let e : Fin (10 * m - 3) → JVtx m hm3 := fun i => L.get (i.cast hLlen.symm)
  have hmem_inv : ∀ a : JVtx m hm3, ∃ i : Fin (10 * m - 3), e i = a := fun a => by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (mem_Jlist hm3 a)
    exact ⟨j.cast hLlen, by simpa [e] using hj⟩
  let inv : JVtx m hm3 → Fin (10 * m - 3) := fun a => Classical.choose (hmem_inv a)
  have hinv : ∀ a, e (inv a) = a := fun a => Classical.choose_spec (hmem_inv a)
  have he : ∀ i, inv (e i) = i := fun i => by
    have := nodup_get_eq hLn (hinv (e i))
    exact Fin.ext (by simpa [e] using congrArg Fin.val this)
  let G : Rel (10 * m - 3) := fun u v => Fm m hm3 (e u) (e v)
  have hmt := Fm_minimally_tough_4 hm hodd
  have hmin : m - 3 ≤ minDeg G :=
    le_minDeg_of_forall (by omega) (transport_deg_ge hinv he (Fm_deg_ge hm hodd))
  exact ⟨G, transport_simple (Fm_simple hm3), transport_connected hinv he (Fm_connected hm hodd),
    transport_noncomplete hinv hmt.1, transport_minTough hinv he hmt, hmin⟩

/-- Negative answer to Hasanvand's Problem 4.2 at toughness 4:
    for every `B : Nat`, there exists a simple, connected, noncomplete, minimally 4-tough
    graph on `Fin n` with minimum degree strictly greater than `B`. -/
theorem not_hasanvand_problem_4_2_at_four :
    ∀ B : Nat, ∃ (n : Nat) (G : Fin n → Fin n → Prop),
      Simple G ∧ Connected G ∧ Noncomplete G ∧ MinimallyTough G 4 1 ∧ B < minDeg G := by
  intro B
  let m := 2 * (B + 152) + 1
  have hm : 301 ≤ m := by omega
  have hodd : m % 2 = 1 := by omega
  obtain ⟨G, hs, hc, hnc, hmt, hdeg⟩ := FmFin_properties hm hodd
  exact ⟨10 * m - 3, G, hs, hc, hnc, hmt, by omega⟩

end FixedFour
