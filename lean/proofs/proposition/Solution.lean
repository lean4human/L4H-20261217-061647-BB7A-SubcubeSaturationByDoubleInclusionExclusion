import Target
import Mathlib

open Finset

theorem Dsat.subset_insert {α : Type} [DecidableEq α] {E F c : Finset α} {e : α}
    (hc : c ⊆ E) : c ⊆ insert e F ↔ c ∩ (E \ F) ⊆ {e} := by
  constructor
  · intro h x hx
    simp only [mem_inter, mem_sdiff] at hx
    have := h hx.1
    simp only [mem_insert] at this
    simpa using this.resolve_right hx.2.2
  · intro h x hx
    by_cases hF : x ∈ F
    · exact mem_insert_of_mem hF
    · have : x ∈ c ∩ (E \ F) := by simp [hx, hF, hc hx]
      have := h this
      simp only [mem_singleton] at this
      simp [this]

/-- `H` meets every member of `C`. -/
def Dsat.hit {α : Type} [DecidableEq α] (C : Finset (Finset α)) (H : Finset α) : Prop :=
  ∀ c ∈ C, (c ∩ H).Nonempty

/-- `H` meets every member of `C` and each point of `H` is needed. -/
def Dsat.tight {α : Type} [DecidableEq α] (C : Finset (Finset α)) (H : Finset α) : Prop :=
  Dsat.hit C H ∧ ∀ e ∈ H, ∃ c ∈ C, c ∩ H ⊆ {e}

theorem Dsat.sat_iff {α : Type} [DecidableEq α] {E : Finset α} {C : Finset (Finset α)}
    (hC : ∀ c ∈ C, c ⊆ E) {F : Finset α} (hF : F ⊆ E) :
    sat600 E C F ↔ Dsat.tight C (E \ F) := by
  unfold sat600 Dsat.tight Dsat.hit
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun c hc => ?_, fun e he => ?_⟩
    · obtain ⟨x, hx, hxF⟩ := Finset.not_subset.mp (h1 c hc)
      exact ⟨x, by simp [hx, hxF, hC c hc hx]⟩
    · rw [mem_sdiff] at he
      obtain ⟨c, hc, h⟩ := h2 e he.1 he.2
      exact ⟨c, hc, (Dsat.subset_insert (hC c hc)).mp h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hF, fun c hc hcF => ?_, fun e he heF => ?_⟩
    · obtain ⟨x, hx⟩ := h1 c hc
      simp only [mem_inter, mem_sdiff] at hx
      exact hx.2.2 (hcF hx.1)
    · obtain ⟨c, hc, h⟩ := h2 e (by simp [he, heF])
      exact ⟨c, hc, (Dsat.subset_insert (hC c hc)).mpr h⟩

/-- A smallest set meeting every member of `C` is tight. -/
theorem Dsat.exists_tight {α : Type} [DecidableEq α] {E : Finset α} {C : Finset (Finset α)}
    (hC : ∀ c ∈ C, c ⊆ E) (hne : ∀ c ∈ C, c.Nonempty) :
    ∃ H ⊆ E, Dsat.tight C H := by
  classical
  have h0 : (E.powerset.filter (Dsat.hit C)).Nonempty :=
    ⟨E, by
      simp only [mem_filter, mem_powerset, Subset.refl, true_and]
      intro c hc
      rw [inter_eq_left.mpr (hC c hc)]
      exact hne c hc⟩
  obtain ⟨H, hH, hmin⟩ := exists_min_image _ Finset.card h0
  simp only [mem_filter, mem_powerset] at hH hmin
  refine ⟨H, hH.1, hH.2, fun e he => ?_⟩
  by_contra hcon
  push Not at hcon
  have hhit : Dsat.hit C (H.erase e) := by
    intro c hc
    obtain ⟨x, hx, hxe⟩ := Finset.not_subset.mp (hcon c hc)
    simp only [mem_inter, mem_singleton] at hx hxe
    exact ⟨x, by simp [hx.1, hx.2, hxe]⟩
  have h1 := hmin (H.erase e) ⟨(erase_subset _ _).trans hH.1, hhit⟩
  have h2 := card_erase_lt_of_mem he
  omega

theorem Dsat.sum_sign {β : Type} [DecidableEq β] (s : Finset β) :
    ∑ A ∈ s.powerset, (-1 : ℤ) ^ A.card = if s = ∅ then 1 else 0 :=
  Finset.sum_powerset_neg_one_pow_card

theorem Dsat.sum_pow {β : Type} [DecidableEq β] (s : Finset β) (b : ℤ) :
    ∑ K ∈ s.powerset, b ^ K.card = (1 + b) ^ s.card := by
  have h := Finset.sum_pow_mul_eq_add_pow b 1 s
  simp only [one_pow, mul_one] at h
  rw [h, add_comm]

/-- First inclusion and exclusion: the inner sum runs over sets meeting every member of `D`. -/
theorem Dsat.inner {α : Type} [DecidableEq α] (W : Finset α) (D : Finset (Finset α)) (b : ℤ)
    [DecidablePred (Dsat.hit D)] :
    ∑ A ∈ D.powerset, (-1 : ℤ) ^ A.card * (1 + b) ^ (W \ A.biUnion id).card
      = ∑ K ∈ W.powerset with Dsat.hit D K, b ^ K.card := by
  classical
  have h1 : ∀ A ∈ D.powerset, (-1 : ℤ) ^ A.card * (1 + b) ^ (W \ A.biUnion id).card
      = ∑ K ∈ W.powerset, if ∀ c ∈ A, c ∩ K = ∅ then (-1 : ℤ) ^ A.card * b ^ K.card else 0 := by
    intro A _
    rw [← Dsat.sum_pow, mul_sum, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext K
    simp only [mem_powerset, mem_filter, subset_sdiff, and_congr_right_iff]
    intro _
    rw [disjoint_biUnion_right]
    simp only [id, disjoint_iff_inter_eq_empty, inter_comm]
  rw [sum_congr rfl h1, sum_comm, sum_filter]
  apply sum_congr rfl
  intro K _
  rw [← sum_filter, ← sum_mul]
  have h2 : D.powerset.filter (fun A => ∀ c ∈ A, c ∩ K = ∅)
      = (D.filter fun c => c ∩ K = ∅).powerset := by
    ext A
    simp only [mem_filter, mem_powerset, subset_iff]
    constructor
    · rintro ⟨h, h'⟩ c hc
      exact ⟨h hc, h' c hc⟩
    · intro h
      exact ⟨fun c hc => (h hc).1, fun c hc => (h hc).2⟩
  rw [h2, Dsat.sum_sign]
  have h3 : (D.filter fun c => c ∩ K = ∅) = ∅ ↔ Dsat.hit D K := by
    simp [filter_eq_empty_iff, Dsat.hit, nonempty_iff_ne_empty]
  by_cases h : Dsat.hit D K
  · simp [h3.mpr h, h]
  · rw [ite_eq_right (fun h' => h (h3.mp h')), ite_eq_right h, zero_mul]

/-- Points of `H` that are not needed. -/
def Dsat.idle {α : Type} [DecidableEq α] (C : Finset (Finset α)) (H : Finset α) : Finset α :=
  H.filter fun e => ∀ c ∈ C, ¬ c ∩ H ⊆ {e}

theorem Dsat.hit_iff {α : Type} [DecidableEq α] {C : Finset (Finset α)} {U K : Finset α}
    (hUK : Disjoint U K) :
    Dsat.hit ((C.filter fun c => (c ∩ U).card ≤ 1).image fun c => c \ U) K ↔
      Dsat.hit C (U ∪ K) ∧ U ⊆ Dsat.idle C (U ∪ K) := by
  constructor
  · intro h
    have key : ∀ c ∈ C, (c ∩ U).card ≤ 1 → ∃ x ∈ c, x ∈ K := by
      intro c hc h1
      obtain ⟨x, hx⟩ := h (c \ U) (mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, h1⟩, rfl⟩)
      simp only [mem_inter, mem_sdiff] at hx
      exact ⟨x, hx.1.1, hx.2⟩
    constructor
    · intro c hc
      by_cases h1 : (c ∩ U).card ≤ 1
      · obtain ⟨x, hx, hxK⟩ := key c hc h1
        exact ⟨x, by simp [hx, hxK]⟩
      · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (c ∩ U).card by omega)
        rw [mem_inter] at hx
        exact ⟨x, by simp [hx.1, hx.2]⟩
    · intro e he
      refine mem_filter.mpr ⟨mem_union_left _ he, fun c hc hsub => ?_⟩
      have h1 : (c ∩ U).card ≤ 1 := by
        calc (c ∩ U).card ≤ ({e} : Finset α).card :=
              card_le_card ((inter_subset_inter_left subset_union_left).trans hsub)
          _ = 1 := card_singleton e
      obtain ⟨x, hx, hxK⟩ := key c hc h1
      have hxe : x ∈ ({e} : Finset α) := hsub (by simp [hx, hxK])
      rw [mem_singleton] at hxe
      exact disjoint_left.mp hUK he (hxe ▸ hxK)
  · rintro ⟨h1, h2⟩ c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
    obtain ⟨hcC, hcard⟩ := mem_filter.mp hc
    by_contra hcon
    have hno : ∀ x ∈ c, x ∉ K := by
      intro x hx hxK
      exact hcon ⟨x, by
        simp only [mem_inter, mem_sdiff]
        exact ⟨⟨hx, fun hU => disjoint_left.mp hUK hU hxK⟩, hxK⟩⟩
    obtain ⟨e, he⟩ := h1 c hcC
    simp only [mem_inter, mem_union] at he
    have heU : e ∈ U := he.2.resolve_right (hno e he.1)
    have hid := (mem_filter.mp (h2 heU)).2 c hcC
    apply hid
    intro x hx
    simp only [mem_inter, mem_union] at hx
    have hxU : x ∈ U := hx.2.resolve_right (hno x hx.1)
    rw [mem_singleton]
    exact card_le_one.mp hcard x (by simp [hx.1, hxU]) e (by simp [he.1, heU])

/-- Second inclusion and exclusion: the double sum is the sum of `b ^ |H|` over tight `H`. -/
theorem Dsat.outer {α : Type} [DecidableEq α] (E : Finset α) (C : Finset (Finset α)) (b : ℤ)
    [DecidablePred (Dsat.tight C)] :
    (∑ U ∈ E.powerset, (-1 : ℤ) ^ U.card * b ^ U.card *
      ∑ A ∈ ((C.filter fun c => (c ∩ U).card ≤ 1).image fun c => c \ U).powerset,
        (-1 : ℤ) ^ A.card * (1 + b) ^ ((E \ U) \ A.biUnion id).card)
      = ∑ H ∈ E.powerset with Dsat.tight C H, b ^ H.card := by
  classical
  have h1 : ∀ U ∈ E.powerset, (-1 : ℤ) ^ U.card * b ^ U.card *
      ∑ A ∈ ((C.filter fun c => (c ∩ U).card ≤ 1).image fun c => c \ U).powerset,
        (-1 : ℤ) ^ A.card * (1 + b) ^ ((E \ U) \ A.biUnion id).card
      = ∑ H ∈ E.powerset,
        if Dsat.hit C H ∧ U ⊆ Dsat.idle C H then (-1 : ℤ) ^ U.card * b ^ H.card else 0 := by
    intro U hU
    rw [mem_powerset] at hU
    rw [Dsat.inner, mul_sum, ← sum_filter]
    refine sum_bij' (fun K _ => U ∪ K) (fun H _ => H \ U) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      simp only [mem_filter, mem_powerset, subset_sdiff] at hK ⊢
      exact ⟨union_subset hU hK.1.1, (Dsat.hit_iff hK.1.2.symm).mp hK.2⟩
    · intro H hH
      simp only [mem_filter, mem_powerset] at hH ⊢
      have hUH : U ⊆ H := hH.2.2.trans (filter_subset _ _)
      refine ⟨sdiff_subset_sdiff hH.1 (Subset.refl _), ?_⟩
      rw [Dsat.hit_iff disjoint_sdiff, union_sdiff_of_subset hUH]
      exact hH.2
    · intro K hK
      simp only [mem_filter, mem_powerset, subset_sdiff] at hK
      exact union_sdiff_cancel_left hK.1.2.symm
    · intro H hH
      simp only [mem_filter, mem_powerset] at hH
      exact union_sdiff_of_subset (hH.2.2.trans (filter_subset _ _))
    · intro K hK
      simp only [mem_filter, mem_powerset, subset_sdiff] at hK
      rw [card_union_of_disjoint hK.1.2.symm, pow_add, mul_assoc]
  rw [sum_congr rfl h1, sum_comm, sum_filter]
  apply sum_congr rfl
  intro H hH
  rw [mem_powerset] at hH
  by_cases hhit : Dsat.hit C H
  · simp only [hhit, true_and]
    rw [← sum_filter, ← sum_mul]
    have h2 : E.powerset.filter (fun U => U ⊆ Dsat.idle C H) = (Dsat.idle C H).powerset := by
      ext U
      simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
      exact fun h => h.trans ((filter_subset _ _).trans hH)
    rw [h2, Dsat.sum_sign]
    have h3 : Dsat.idle C H = ∅ ↔ Dsat.tight C H := by
      simp only [Dsat.idle, Dsat.tight, filter_eq_empty_iff, hhit, true_and, not_forall, not_not,
        exists_prop]
    by_cases h : Dsat.tight C H
    · rw [ite_eq_left (h3.mpr h), ite_eq_left h, one_mul]
    · rw [ite_eq_right (fun h' => h (h3.mp h')), ite_eq_right h, zero_mul]
  · have h4 : ¬ Dsat.tight C H := fun h => hhit h.1
    simp [hhit, h4]

/-- The generic statement: the formula computes the saturation number of any finite family of
nonempty subsets of a finite set. -/
theorem Dsat.main {α : Type} [DecidableEq α] (E : Finset α) (C : Finset (Finset α))
    (hC : ∀ c ∈ C, c ⊆ E) (hne : ∀ c ∈ C, c.Nonempty) : exact600 E C (eval600 E C) := by
  classical
  set T := E.powerset.filter (Dsat.tight C) with hT
  have hTne : T.Nonempty := by
    obtain ⟨H, hH, ht⟩ := Dsat.exists_tight hC hne
    exact ⟨H, by simp [hT, hH, ht]⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image T Finset.card hTne
  have hME : M ⊆ E ∧ Dsat.tight C M := by simpa [hT] using hM
  have hval : eval600 E C = E.card - M.card := by
    have hZ := Dsat.outer E C ((2 ^ E.card + 1 : ℕ) : ℤ)
    unfold eval600
    simp only
    rw [hZ]
    have hcast : (∑ H ∈ E.powerset with Dsat.tight C H, ((2 ^ E.card + 1 : ℕ) : ℤ) ^ H.card)
        = ((∑ H ∈ T, (2 ^ E.card + 1) ^ H.card : ℕ) : ℤ) := by
      rw [hT]; push_cast; rfl
    rw [hcast, Int.natAbs_natCast]
    congr 1
    have hlow : (2 ^ E.card + 1) ^ M.card ≤ ∑ H ∈ T, (2 ^ E.card + 1) ^ H.card :=
      single_le_sum (f := fun H : Finset α => (2 ^ E.card + 1) ^ H.card)
        (fun _ _ => Nat.zero_le _) hM
    have hup : ∑ H ∈ T, (2 ^ E.card + 1) ^ H.card < (2 ^ E.card + 1) ^ (M.card + 1) := by
      calc ∑ H ∈ T, (2 ^ E.card + 1) ^ H.card
          ≤ ∑ H ∈ T, (2 ^ E.card + 1) ^ M.card :=
            sum_le_sum fun H hH => Nat.pow_le_pow_right (Nat.succ_pos _) (hmax H hH)
        _ = T.card * (2 ^ E.card + 1) ^ M.card := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ E.card * (2 ^ E.card + 1) ^ M.card := by
            apply Nat.mul_le_mul_right
            rw [← card_powerset]
            exact card_filter_le _ _
        _ < (2 ^ E.card + 1) * (2 ^ E.card + 1) ^ M.card :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) _)
        _ = (2 ^ E.card + 1) ^ (M.card + 1) := by rw [pow_succ, mul_comm]
    exact Nat.log_eq_of_pow_le_of_lt_pow hlow hup
  rw [hval]
  refine ⟨⟨E \ M, ?_, card_sdiff_of_subset hME.1⟩, fun F hF => ?_⟩
  · rw [Dsat.sat_iff hC sdiff_subset, Finset.sdiff_sdiff_eq_self hME.1]
    exact hME.2
  · have hFE := hF.1
    have ht := (Dsat.sat_iff hC hFE).mp hF
    have h1 := hmax (E \ F) (by simp [hT, ht])
    rw [card_sdiff_of_subset hFE] at h1
    have h2 := card_le_card hFE
    omega

theorem Dsat.cube_nonempty {m : ℕ} (hm : 1 ≤ m) : (cube600 m).Nonempty := by
  let i0 : Fin m := ⟨0, hm⟩
  let v : V600 m := fun i => decide (i = i0)
  refine ⟨{fun _ => false, v}, ?_⟩
  unfold cube600
  rw [mem_biUnion]
  refine ⟨fun _ => false, mem_univ _, mem_image.mpr ⟨v, ?_, rfl⟩⟩
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [card_eq_one]
  refine ⟨i0, ?_⟩
  ext i
  simp [v]

theorem wishpool_solution : wishpool_target_prop := by
  intro d m hm _
  apply Dsat.main
  · intro c hc
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hf).2.2
  · intro c hc
    obtain ⟨f, _, rfl⟩ := mem_image.mp hc
    exact (Dsat.cube_nonempty (by omega)).image _
