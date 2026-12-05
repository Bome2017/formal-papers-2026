module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Paata Ivanisvili and Shengtong Zhang, "A proof of the
Holmes--Holroyd--Ramirez cyclic-product conjecture", arXiv:2609.27843 (v1),
https://arxiv.org/abs/2609.27843v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2609_27843/README.md. -/

public import Papers.arxiv_2609_27843.Defs

/-!
# Superlevel Sets and Lipschitz Isoperimetry (`arXiv:2609.27843`)

Formalization of Sections 5 and 6 of Paata Ivanisvili and Shengtong Zhang,
"A proof of the Holmes--Holroyd--Ramirez cyclic-product conjecture" (`arXiv:2609.27843`):

1. **Steep trapezoid properties**: bounds, circular Lipschitz-1 regularity, endpoint attainment,
   superlevel cardinalities, and total sum of steep circular trapezoids.
2. **Layer-cake formula and superlevel majorization criterion**: `\label{eq:layer}` for decreasing
   rearrangements of bounded integer sequences on `ZMod m` and superlevel majorization.
3. **Clipping lemma**: concavity transfer for `u ↦ min c u`.
4. **Full-amplitude lemma**: discrete two-arc IVT on `ZMod m` and
   majorization when `v` attains both `μ` and `M`.
5. **Padded comparison**: majorization comparison between
   the trapezoid superlevel vector and `paddedSuperlevel`.
6. **Smaller box lemma**: majorization when `[min v, max v] ⊊ [μ, M]`.
7. **Lipschitz isoperimetry**: `CyclicProduct.lipschitz_isoperimetry`.

## Main declarations

* `CyclicProduct.steepSuperlevel`, `CyclicProduct.IsSteepTrapezoid.two_le`,
  `CyclicProduct.IsSteepTrapezoid.mem_Icc`, `CyclicProduct.IsSteepTrapezoid.isCircularLipOne`,
  `CyclicProduct.IsSteepTrapezoid.exists_eq_max`, `CyclicProduct.IsSteepTrapezoid.exists_eq_min`,
  `CyclicProduct.IsSteepTrapezoid.superlevelCard_eq`,
  `CyclicProduct.IsSteepTrapezoid.superlevelVec_eq`,
  `CyclicProduct.IsSteepTrapezoid.sum_eq_of_plateau`
* `CyclicProduct.prefixSum_decSort_toFin_eq_layerCake`,
  `CyclicProduct.sum_superlevelVec_eq_sum_sub`,
  `CyclicProduct.zmodMajorizes_of_sum_min_superlevelVec_le`
* `CyclicProduct.sum_min_le_of_majorizedBy`
* `CyclicProduct.two_arc_ivt_card_ge_two`,
  `CyclicProduct.superlevelVec_majorizedBy_of_full_amplitude`,
  `CyclicProduct.zmodMajorizes_of_full_amplitude`
* `CyclicProduct.paddedSuperlevel`, `CyclicProduct.paddedSuperlevel_prefixSum_sub_eq`,
  `CyclicProduct.steepSuperlevel_majorizedBy_paddedSuperlevel`
* `CyclicProduct.zmodMajorizes_of_smaller_box`,
  `CyclicProduct.zmodMajorizes_of_ssubset_box`
* `CyclicProduct.lipschitz_isoperimetry`

## Source correspondence

* `max_cyclic.tex`, Section 5:
  `CyclicProduct.IsSteepTrapezoid.superlevelCard_eq`,
  `CyclicProduct.IsSteepTrapezoid.superlevelVec_eq`,
  `CyclicProduct.IsSteepTrapezoid.sum_eq_of_plateau`.
* Section 5: `CyclicProduct.prefixSum_decSort_toFin_eq_layerCake`,
  `CyclicProduct.sum_superlevelVec_eq_sum_sub`,
  `CyclicProduct.zmodMajorizes_of_sum_min_superlevelVec_le`.
* Section 5: `CyclicProduct.sum_min_le_of_majorizedBy`.
* Section 5: `CyclicProduct.two_arc_ivt_card_ge_two`,
  `CyclicProduct.superlevelVec_majorizedBy_of_full_amplitude`,
  `CyclicProduct.zmodMajorizes_of_full_amplitude`.
* Section 6: `CyclicProduct.paddedSuperlevel`,
  `CyclicProduct.paddedSuperlevel_prefixSum_sub_eq`,
  `CyclicProduct.steepSuperlevel_majorizedBy_paddedSuperlevel`.
* Section 6: `CyclicProduct.zmodMajorizes_of_smaller_box`,
  `CyclicProduct.zmodMajorizes_of_ssubset_box`.
* Section 6: `CyclicProduct.lipschitz_isoperimetry`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace CyclicProduct

/-! ### Helper lemmas -/

private lemma two_mul_sum_range_cast (p : ℕ) :
    2 * ∑ i ∈ Finset.range p, (i : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma card_fin_lt {n k : ℕ} (hk : k ≤ n) : #{i : Fin n | i.val < k} = k := by
  have hbij : Finset.univ.filter (fun i : Fin n ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma card_zmod_filter_val {m : ℕ} [NeZero m] (P : ℕ → Prop) [DecidablePred P] :
    #{t : ZMod m | P t.val} = #{x ∈ Finset.range m | P x} := by
  refine Finset.card_bij (fun (t : ZMod m) _ ↦ t.val) ?_ (fun _ _ _ _ h ↦ ZMod.val_injective m h)
    fun x hx ↦ ?_
  · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt t),
      (Finset.mem_filter.mp ht).2⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx
    exact ⟨(x : ZMod m), by simp [ZMod.val_natCast_of_lt hx.1, hx.2], ZMod.val_natCast_of_lt hx.1⟩

private lemma antitone_fin_of_succ_le {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ (i : ℕ) (hi : i + 1 < n), f ⟨i + 1, hi⟩ ≤ f ⟨i, by omega⟩) :
    Antitone f := by
  have hdist : ∀ d (i j : Fin n), j.val = i.val + d → f j ≤ f i := by
    intro d
    induction d with
    | zero => intro i j hij; rw [Fin.ext (by omega : j.val = i.val)]
    | succ d ih =>
      intro i j hij
      have hj := j.isLt
      have hstep := hf (i.val + d) (by omega)
      have hfin : (⟨i.val + d + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [hfin] at hstep
      exact hstep.trans (ih i ⟨i.val + d, by omega⟩ rfl)
  exact fun i j hij ↦ hdist (j.val - i.val) i j (by change i.val ≤ j.val at hij; omega)

private lemma majorizedBy_of_antitone_diff {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) (hdiff : Antitone (b - a))
    (hsum : ∑ i, a i = ∑ i, b i) :
    TauCeti.MajorizedBy a b := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone ha, TauCeti.decSort_eq_self_of_antitone hb,
    ← TauCeti.prefixSum_min k a, ← TauCeti.prefixSum_min k b]
  set m := min k n
  by_cases hmn : m < n
  · set c := (b - a) ⟨m, hmn⟩
    rcases le_total 0 c with hc | hc
    · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hd : c ≤ (b - a) i := hdiff (Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le)
      simp only [Pi.sub_apply] at hd; linarith
    · have htail : ∑ i : Fin n with ¬ i.val < m, (b - a) i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦
          (hdiff (Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hi).2))).trans hc
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ i.val < m) (b - a)
      have hsum0 : ∑ i : Fin n, (b - a) i = 0 := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, sub_self]
      rw [hsum0] at hsplit
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      have hge : 0 ≤ ∑ i : Fin n with i.val < m, (b - a) i := by linarith
      simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hge; linarith
  · rw [TauCeti.prefixSum_of_le (not_lt.mp hmn), TauCeti.prefixSum_of_le (not_lt.mp hmn), hsum]

private lemma antitone_filter_ge_eq_lt_card {n : ℕ} {α : Type*} [LinearOrder α]
    {u : Fin n → α} (hu : Antitone u) (a : α) :
    Finset.univ.filter (fun i : Fin n ↦ a ≤ u i) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < #{j : Fin n | a ≤ u j}) := by
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ a ≤ u i)
  ext i
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hi).2.trans
        (hu (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)))⟩
    have hle := Finset.card_le_card hsub
    rw [card_fin_lt (Nat.succ_le_of_lt i.isLt)] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩
  · intro hi
    have hi_lt : i.val < S.card := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (Finset.mem_filter.mp hj).2.trans (hu (Fin.le_def.mpr (not_lt.mp hge)))⟩)⟩
    have hle := Finset.card_le_card hsub
    rw [card_fin_lt i.isLt.le] at hle; omega

private lemma int_sub_eq_sum_ite {μ z : ℤ} {Δ : ℕ} (hz : μ ≤ z ∧ z ≤ μ + (Δ : ℤ)) :
    z - μ = ∑ j : Fin Δ, (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ z then (1 : ℤ) else 0) := by
  have hlt : ∀ j : Fin Δ, (μ + ((j.val + 1 : ℕ) : ℤ) ≤ z) ↔ j.val < (z - μ).toNat := fun j ↦ by
    omega
  have hcard : (∑ j : Fin Δ, (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ z then (1 : ℤ) else 0)) =
      ((#{j : Fin Δ | j.val < (z - μ).toNat} : ℕ) : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : μ + ((j.val + 1 : ℕ) : ℤ) ≤ z
    · simp only [hj, ↓reduceIte, (hlt j).mp hj, Nat.cast_one]
    · simp only [hj, ↓reduceIte, mt (hlt j).mpr hj, Nat.cast_zero]
  rw [hcard, card_fin_lt (by omega : (z - μ).toNat ≤ Δ)]; omega

private lemma sum_sub_eq_sum_superlevelCard_int {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ)
    (v : ZMod m → ℤ) (hv : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ)) :
    ∑ t : ZMod m, (v t - μ) = ∑ j : Fin Δ, (superlevelCard μ v (j.val + 1) : ℤ) := by
  calc
    ∑ t : ZMod m, (v t - μ)
        = ∑ t : ZMod m, ∑ j : Fin Δ,
            (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ v t then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun t _ ↦ int_sub_eq_sum_ite (hv t)
    _ = ∑ j : Fin Δ, ∑ t : ZMod m,
          (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ v t then (1 : ℤ) else 0) := Finset.sum_comm
    _ = ∑ j : Fin Δ, (superlevelCard μ v (j.val + 1) : ℤ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [superlevelCard_def, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> simp

private lemma discrete_ivt_down {f : ℕ → ℤ} {d : ℕ} {w : ℤ}
    (hf : ∀ k, |f (k + 1) - f k| ≤ 1) (h0 : w < f 0) (hd : f d < w) :
    ∃ k, 0 < k ∧ k < d ∧ f k = w := by
  have hex : ∃ k, f k ≤ w := ⟨d, hd.le⟩
  classical
  let k₀ := Nat.find hex
  have hk₀_le : f k₀ ≤ w := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0le; rw [show k₀ = 0 by omega] at hk₀_le; omega
  have hk₀_prev : w < f (k₀ - 1) := by
    by_contra hle; exact Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one) (not_lt.mp hle)
  have hstep := hf (k₀ - 1)
  rw [Nat.sub_add_cancel hk₀_pos, abs_le] at hstep
  have hk₀_lt : k₀ < d := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
    · omega
    · exact Nat.find_min hex hlt hd.le
  exact ⟨k₀, hk₀_pos, hk₀_lt, by omega⟩

private def padBlock (α n Δ : ℕ) (a b : ℝ) (x : Fin n → ℝ) (j : Fin Δ) : ℝ :=
  if h₁ : j.val < α then a
  else if h₂ : j.val < α + n then x ⟨j.val - α, by omega⟩
  else b

private lemma padBlock_antitone {α n β Δ : ℕ} (hΔ : α + n + β = Δ) {a b : ℝ} {x : Fin n → ℝ}
    (hab : b ≤ a) (hx : Antitone x) (hxB : ∀ i, b ≤ x i ∧ x i ≤ a) :
    Antitone (padBlock α n Δ a b x) := by
  intro i j hij; change i.val ≤ j.val at hij; dsimp only [padBlock]
  split_ifs
  all_goals first
    | exact le_rfl | exact hab | exact (hxB _).1 | exact (hxB _).2
    | exact hx (Fin.le_def.mpr (by simp; omega)) | omega

private lemma prefixSum_padBlock_le_left {α n β Δ : ℕ} (hΔ : α + n + β = Δ) {a b : ℝ}
    (x : Fin n → ℝ) {p : ℕ} (hp : p ≤ α) :
    TauCeti.prefixSum p (padBlock α n Δ a b x) = (p : ℝ) * a := by
  rw [TauCeti.prefixSum_def]
  have hcongr : ∑ j : Fin Δ with j.val < p, padBlock α n Δ a b x j =
      ∑ j : Fin Δ with j.val < p, a :=
    Finset.sum_congr rfl fun j hj ↦ by simp [padBlock, (Finset.mem_filter.mp hj).2.trans_le hp]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fin_lt (hp.trans (by omega))]

private lemma prefixSum_padBlock_mid {α n β Δ : ℕ} (hΔ : α + n + β = Δ) {a b : ℝ}
    (x : Fin n → ℝ) {t : ℕ} (ht : t ≤ n) :
    TauCeti.prefixSum (α + t) (padBlock α n Δ a b x) =
      (α : ℝ) * a + TauCeti.prefixSum t x := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  have hpart : Finset.univ.filter (fun j : Fin Δ ↦ j.val < α + t) =
      Finset.univ.filter (fun j : Fin Δ ↦ j.val < α) ∪
        Finset.univ.filter (fun j : Fin Δ ↦ α ≤ j.val ∧ j.val < α + t) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin Δ ↦ j.val < α))
      (Finset.univ.filter (fun j : Fin Δ ↦ α ≤ j.val ∧ j.val < α + t)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hleft : ∑ j : Fin Δ with j.val < α, padBlock α n Δ a b x j = (α : ℝ) * a := by
    have h := prefixSum_padBlock_le_left hΔ (a := a) (b := b) x (p := α) le_rfl
    rwa [TauCeti.prefixSum_def] at h
  have hright : ∑ j : Fin Δ with α ≤ j.val ∧ j.val < α + t, padBlock α n Δ a b x j =
      ∑ i : Fin n with i.val < t, x i := by
    refine Finset.sum_bij (fun (j : Fin Δ) hj ↦ ⟨j.val - α, by
      have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
    · intro i hi; have hii := (Finset.mem_filter.mp hi).2
      refine ⟨⟨α + i.val, by omega⟩, by simp [hii], by ext; simp⟩
    · intro j hj; have hjm := (Finset.mem_filter.mp hj).2
      simp [padBlock, show ¬ j.val < α by omega, show j.val < α + n by omega]
  rw [hleft, hright]

private lemma prefixSum_padBlock_ge_right {α n β Δ : ℕ} (hΔ : α + n + β = Δ) {a b : ℝ}
    (x : Fin n → ℝ) {p : ℕ} (hp1 : α + n ≤ p) (hp2 : p ≤ Δ) :
    TauCeti.prefixSum p (padBlock α n Δ a b x) =
      (α : ℝ) * a + (∑ i : Fin n, x i) + ((p - (α + n) : ℕ) : ℝ) * b := by
  rw [TauCeti.prefixSum_def]
  have hpart : Finset.univ.filter (fun j : Fin Δ ↦ j.val < p) =
      Finset.univ.filter (fun j : Fin Δ ↦ j.val < α + n) ∪
        Finset.univ.filter (fun j : Fin Δ ↦ α + n ≤ j.val ∧ j.val < p) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin Δ ↦ j.val < α + n))
      (Finset.univ.filter (fun j : Fin Δ ↦ α + n ≤ j.val ∧ j.val < p)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hmid : ∑ j : Fin Δ with j.val < α + n, padBlock α n Δ a b x j =
      (α : ℝ) * a + ∑ i : Fin n, x i := by
    have h := prefixSum_padBlock_mid hΔ x (a := a) (b := b) (t := n) le_rfl
    rwa [TauCeti.prefixSum_def, TauCeti.prefixSum_of_le le_rfl] at h
  have htail : ∑ j : Fin Δ with α + n ≤ j.val ∧ j.val < p, padBlock α n Δ a b x j =
      ((p - (α + n) : ℕ) : ℝ) * b := by
    have hcongr : ∑ j : Fin Δ with α + n ≤ j.val ∧ j.val < p, padBlock α n Δ a b x j =
        ∑ j : Fin Δ with α + n ≤ j.val ∧ j.val < p, b :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjm := (Finset.mem_filter.mp hj).2
        simp [padBlock, show ¬ j.val < α by omega, show ¬ j.val < α + n by omega]
    have hcard : #{j : Fin Δ | α + n ≤ j.val ∧ j.val < p} = p - (α + n) := by
      rw [← Nat.card_Ico (α + n) p]
      refine Finset.card_bij (fun (j : Fin Δ) _ ↦ j.val)
        (fun j hj ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_
      have hkm := Finset.mem_Ico.mp hk
      exact ⟨⟨k, hkm.2.trans_le hp2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hmid, htail, add_assoc]

private lemma majorizedBy_padBlock {α n β Δ : ℕ} (hΔ : α + n + β = Δ) {a b : ℝ}
    (hab : b ≤ a) {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hxB : ∀ i, b ≤ x i ∧ x i ≤ a) (hyB : ∀ i, b ≤ y i ∧ y i ≤ a)
    (hxy : TauCeti.MajorizedBy x y) :
    TauCeti.MajorizedBy (padBlock α n Δ a b x) (padBlock α n Δ a b y) := by
  have hxpad : Antitone (padBlock α n Δ a b x) := padBlock_antitone hΔ hab hx hxB
  have hypad : Antitone (padBlock α n Δ a b y) := padBlock_antitone hΔ hab hy hyB
  have hsum : ∑ j : Fin Δ, padBlock α n Δ a b x j = ∑ j : Fin Δ, padBlock α n Δ a b y j := by
    have hx' := prefixSum_padBlock_ge_right hΔ x (a := a) (b := b) (p := Δ) (by omega) le_rfl
    have hy' := prefixSum_padBlock_ge_right hΔ y (a := a) (b := b) (p := Δ) (by omega) le_rfl
    rw [TauCeti.prefixSum_of_le le_rfl] at hx' hy'; rw [hx', hy', hxy.sum_eq]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone hxpad, TauCeti.decSort_eq_self_of_antitone hypad,
    ← TauCeti.prefixSum_min k (padBlock α n Δ a b x),
    ← TauCeti.prefixSum_min k (padBlock α n Δ a b y)]
  set p := min k Δ; have hp : p ≤ Δ := min_le_right k Δ
  by_cases hp1 : p ≤ α
  · rw [prefixSum_padBlock_le_left hΔ x hp1, prefixSum_padBlock_le_left hΔ y hp1]
  · by_cases hp2 : p ≤ α + n
    · obtain ⟨t, hpt⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hp1)
      rw [hpt, prefixSum_padBlock_mid hΔ x (by omega), prefixSum_padBlock_mid hΔ y (by omega)]
      have hsub := TauCeti.weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy t
      rw [TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy] at hsub
      linarith
    · rw [prefixSum_padBlock_ge_right hΔ x (by omega) hp,
        prefixSum_padBlock_ge_right hΔ y (by omega) hp, hxy.sum_eq]

/-! ### 1. Steep trapezoid properties -/

section SteepTrapezoid

/-- The superlevel vector `(H + 2 * (Δ - 1), ..., H)` of a steep circular trapezoid with top
plateau length `H` and amplitude `Δ`. -/
def steepSuperlevel (Δ : ℕ) (H : ℝ) (j : Fin Δ) : ℝ :=
  H + 2 * ((Δ - 1 - j.val : ℕ) : ℝ)

theorem steepSuperlevel_def (Δ : ℕ) (H : ℝ) :
    steepSuperlevel Δ H = fun j : Fin Δ ↦ H + 2 * ((Δ - 1 - j.val : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem steepSuperlevel_apply (Δ : ℕ) (H : ℝ) (j : Fin Δ) :
    steepSuperlevel Δ H j = H + 2 * ((Δ - 1 - j.val : ℕ) : ℝ) := rfl

/-- `steepSuperlevel Δ H` is antitone (nonincreasing). -/
theorem steepSuperlevel_antitone (Δ : ℕ) (H : ℝ) : Antitone (steepSuperlevel Δ H) := by
  intro i j hij; rw [steepSuperlevel_apply, steepSuperlevel_apply]
  have hcast : ((Δ - 1 - j.val : ℕ) : ℝ) ≤ ((Δ - 1 - i.val : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left hij (Δ - 1))
  linarith

private lemma steepSuperlevel_mem_Icc {Δ : ℕ} {H m : ℝ} (hH0 : 0 ≤ H)
    (hHm : H + 2 * ((Δ : ℝ) - 1) ≤ m) (i : Fin Δ) :
    0 ≤ steepSuperlevel Δ H i ∧ steepSuperlevel Δ H i ≤ m := by
  rw [steepSuperlevel_apply]
  have h1 : 0 ≤ ((Δ - 1 - i.val : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((Δ - 1 - i.val : ℕ) : ℝ) ≤ (Δ : ℝ) - 1 := by
    calc ((Δ - 1 - i.val : ℕ) : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      _ = (Δ : ℝ) - 1 := by rw [Nat.cast_sub (Nat.succ_le_of_lt i.pos), Nat.cast_one]
  constructor <;> linarith

/-- Partial sums of `steepSuperlevel Δ H` for `p ≤ Δ`. -/
theorem prefixSum_steepSuperlevel {Δ p : ℕ} (H : ℝ) (hp : p ≤ Δ) :
    TauCeti.prefixSum p (steepSuperlevel Δ H) = (p : ℝ) * (H + 2 * (Δ : ℝ) - (p : ℝ) - 1) := by
  let f : ℕ → ℝ := fun i ↦ H + 2 * ((Δ - 1 - i : ℕ) : ℝ)
  have heq : steepSuperlevel Δ H = fun j : Fin Δ ↦ f j := rfl
  rw [heq, TauCeti.prefixSum_eq_sum_range p f, min_eq_left hp]
  have hcongr : ∑ i ∈ Finset.range p, f i =
      ∑ i ∈ Finset.range p, (H + 2 * (Δ : ℝ) - 2 - 2 * (i : ℝ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    dsimp only [f]
    rw [Nat.cast_sub (by omega : i ≤ Δ - 1), Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, two_mul_sum_range_cast]
  ring

/-- Total sum of `steepSuperlevel Δ H` equals `Δ * (H + Δ - 1)` when `1 ≤ Δ`. -/
theorem sum_steepSuperlevel (Δ : ℕ) (H : ℝ) :
    ∑ j : Fin Δ, steepSuperlevel Δ H j = (Δ : ℝ) * (H + (Δ : ℝ) - 1) := by
  rw [← TauCeti.prefixSum_of_le (k := Δ) le_rfl (steepSuperlevel Δ H),
    prefixSum_steepSuperlevel H le_rfl]
  ring

/-- Any steep trapezoid has `μ < M`. -/
theorem IsSteepTrapezoid.lt {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : μ < M :=
  ((isSteepTrapezoid_def μ M τ).mp hτ).1

/-- Any steep trapezoid has modulus `2 ≤ m`. -/
theorem IsSteepTrapezoid.two_le {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : 2 ≤ m := by
  obtain ⟨_, H, L, hH, hL, hm, _⟩ := (isSteepTrapezoid_def μ M τ).mp hτ; omega

/-- Any steep trapezoid has modulus `1 ≤ m`. -/
theorem IsSteepTrapezoid.one_le {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : 1 ≤ m :=
  Nat.le_trans (by decide) hτ.two_le

/-- Any steep trapezoid has `[NeZero m]`. -/
theorem IsSteepTrapezoid.neZero {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : NeZero m :=
  ⟨by have := hτ.one_le; omega⟩

private lemma stdSteepTrapezoid_mem_Icc {m : ℕ} {μ M : ℤ} {H L : ℕ}
    (hμM : μ < M) (hL : 1 ≤ L) (hm : H + L + 2 * ((M - μ).toNat - 1) = m) (t : ZMod m) :
    μ ≤ stdSteepTrapezoid m μ M H t ∧ stdSteepTrapezoid m μ M H t ≤ M := by
  have : NeZero m := ⟨by omega⟩
  have ht : t.val < m := ZMod.val_lt t
  have hΔ : ((M - μ).toNat : ℤ) = M - μ := Int.toNat_of_nonneg (by omega)
  rw [stdSteepTrapezoid_def]; split_ifs <;> omega

/-- Every steep `[μ, M]`-trapezoid takes all values in `[μ, M]`. -/
theorem IsSteepTrapezoid.mem_Icc {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) (t : ZMod m) : μ ≤ τ t ∧ τ t ≤ M := by
  obtain ⟨hμM, H, L, _, hL, hm, shift, rev, hval⟩ := (isSteepTrapezoid_def μ M τ).mp hτ
  rw [hval t]; exact stdSteepTrapezoid_mem_Icc hμM hL hm _

private lemma isCircularLipOne_stdSteepTrapezoid {m : ℕ} {μ M : ℤ} {H L : ℕ}
    (hμM : μ < M) (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hm : H + L + 2 * ((M - μ).toNat - 1) = m) :
    IsCircularLipOne (stdSteepTrapezoid m μ M H) := by
  have hm2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  rw [isCircularLipOne_def]; intro t
  have ht : t.val < m := ZMod.val_lt t
  have h1val : (1 : ZMod m).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (by omega : 1 < m)
  have ht1 : (t + 1).val = if t.val + 1 < m then t.val + 1 else 0 := by
    rw [ZMod.val_add, h1val]; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show t.val + 1 = m by omega, Nat.mod_self]
  have hΔ : ((M - μ).toNat : ℤ) = M - μ := Int.toNat_of_nonneg (by omega)
  rw [stdSteepTrapezoid_def, stdSteepTrapezoid_def, abs_le]
  by_cases hwrap : t.val + 1 < m
  · simp only [hwrap, ↓reduceIte] at ht1; rw [ht1]; split_ifs <;> omega
  · simp only [hwrap, ↓reduceIte] at ht1; rw [ht1]; split_ifs <;> omega

/-- Every steep `[μ, M]`-trapezoid is circular Lipschitz-1. -/
theorem IsSteepTrapezoid.isCircularLipOne {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : IsCircularLipOne τ := by
  obtain ⟨hμM, H, L, hH, hL, hm, shift, rev, hval⟩ := (isSteepTrapezoid_def μ M τ).mp hτ
  have hlip := (isCircularLipOne_def _).mp (isCircularLipOne_stdSteepTrapezoid hμM hH hL hm)
  rw [isCircularLipOne_def]; intro t; rw [hval (t + 1), hval t]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show t + 1 + shift = (t + shift) + 1 by ring]; exact hlip (t + shift)
  · simp only [↓reduceIte]
    rw [show (-t + shift) = (-(t + 1) + shift) + 1 by ring, abs_sub_comm]
    exact hlip (-(t + 1) + shift)

private def trapSymmEquiv (m : ℕ) (shift : ZMod m) (rev : Bool) : ZMod m ≃ ZMod m :=
  if rev then (Equiv.neg (ZMod m)).trans (Equiv.addRight shift) else Equiv.addRight shift

private lemma trapSymmEquiv_apply (m : ℕ) (shift : ZMod m) (rev : Bool) (t : ZMod m) :
    trapSymmEquiv m shift rev t = if rev then -t + shift else t + shift := by
  cases rev <;> rfl

/-- Every steep `[μ, M]`-trapezoid attains `M`. -/
theorem IsSteepTrapezoid.exists_eq_max {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : ∃ p : ZMod m, τ p = M := by
  obtain ⟨_, H, L, hH, hL, hm, shift, rev, hval⟩ := (isSteepTrapezoid_def μ M τ).mp hτ
  have : NeZero m := ⟨by omega⟩
  let e := trapSymmEquiv m shift rev
  refine ⟨e.symm 0, ?_⟩
  rw [hval (e.symm 0), ← trapSymmEquiv_apply, Equiv.apply_symm_apply, stdSteepTrapezoid_def,
    ZMod.val_zero]
  split_ifs <;> first | rfl | omega

/-- Every steep `[μ, M]`-trapezoid attains `μ`. -/
theorem IsSteepTrapezoid.exists_eq_min {m : ℕ} {μ M : ℤ} {τ : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) : ∃ q : ZMod m, τ q = μ := by
  obtain ⟨hμM, H, L, _, hL, hm, shift, rev, hval⟩ := (isSteepTrapezoid_def μ M τ).mp hτ
  have : NeZero m := ⟨by omega⟩
  let Δ := (M - μ).toNat; let k := H + (Δ - 1)
  have hklt : k < m := by dsimp only [k, Δ]; omega
  let e := trapSymmEquiv m shift rev
  refine ⟨e.symm (k : ZMod m), ?_⟩
  rw [hval (e.symm (k : ZMod m)), ← trapSymmEquiv_apply, Equiv.apply_symm_apply,
    stdSteepTrapezoid_def, ZMod.val_natCast_of_lt hklt]
  split_ifs <;> first | rfl | (exfalso; dsimp only [k, Δ] at *; omega)

private lemma superlevelCard_stdSteepTrapezoid {m : ℕ} [NeZero m] {μ M : ℤ} {H L k : ℕ}
    (hμM : μ < M) (hL : 1 ≤ L) (hm : H + L + 2 * ((M - μ).toNat - 1) = m)
    (hk1 : 1 ≤ k) (hkΔ : k ≤ (M - μ).toNat) :
    superlevelCard μ (stdSteepTrapezoid m μ M H) k = H + 2 * ((M - μ).toNat - k) := by
  set Δ := (M - μ).toNat
  have hΔ : (Δ : ℤ) = M - μ := Int.toNat_of_nonneg (by omega)
  have hfilter :
      Finset.univ.filter (fun t : ZMod m ↦ μ + (k : ℤ) ≤ stdSteepTrapezoid m μ M H t) =
        Finset.univ.filter (fun t : ZMod m ↦ t.val < H + (Δ - k) ∨ m - (Δ - k) ≤ t.val) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : t.val < m := ZMod.val_lt t; rw [stdSteepTrapezoid_def]; split_ifs <;> omega
  rw [superlevelCard_def, hfilter,
    card_zmod_filter_val (P := fun x ↦ x < H + (Δ - k) ∨ m - (Δ - k) ≤ x)]
  have hsplit : (Finset.range m).filter (fun x : ℕ ↦ x < H + (Δ - k) ∨ m - (Δ - k) ≤ x) =
      Finset.range (H + (Δ - k)) ∪ Finset.Ico (m - (Δ - k)) m := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (H + (Δ - k))) (Finset.Ico (m - (Δ - k)) m) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]; omega

/-- Superlevel cardinality formula `\label{eq:n-tau}` for a steep circular `[μ, M]`-trapezoid
with witness plateau lengths `H, L`. -/
theorem IsSteepTrapezoid.superlevelCard_eq {m : ℕ} [NeZero m] {μ M : ℤ} {τ : ZMod m → ℤ}
    {H L : ℕ} (hμM : μ < M) (hL : 1 ≤ L) (hm : H + L + 2 * ((M - μ).toNat - 1) = m)
    (shift : ZMod m) (rev : Bool)
    (hval : ∀ t, τ t = stdSteepTrapezoid m μ M H (if rev then -t + shift else t + shift))
    (j : Fin (M - μ).toNat) :
    superlevelCard μ τ (j.val + 1) = H + 2 * ((M - μ).toNat - (j.val + 1)) := by
  have heq : τ = stdSteepTrapezoid m μ M H ∘ trapSymmEquiv m shift rev := by
    ext t; rw [Function.comp_apply, trapSymmEquiv_apply, hval t]
  rw [heq, superlevelCard_comp_equiv]
  exact superlevelCard_stdSteepTrapezoid hμM hL hm (Nat.succ_pos j.val) j.isLt

/-- Superlevel vector formula for a steep circular `[μ, M]`-trapezoid with witness plateau
lengths `H, L`. -/
theorem IsSteepTrapezoid.superlevelVec_eq {m : ℕ} [NeZero m] {μ M : ℤ} {τ : ZMod m → ℤ}
    {H L : ℕ} (hμM : μ < M) (hL : 1 ≤ L) (hm : H + L + 2 * ((M - μ).toNat - 1) = m)
    (shift : ZMod m) (rev : Bool)
    (hval : ∀ t, τ t = stdSteepTrapezoid m μ M H (if rev then -t + shift else t + shift)) :
    superlevelVec μ (M - μ).toNat τ = steepSuperlevel (M - μ).toNat (H : ℝ) := by
  ext j
  rw [superlevelVec_apply,
    IsSteepTrapezoid.superlevelCard_eq hμM hL hm shift rev hval j, steepSuperlevel_apply,
    show (M - μ).toNat - (j.val + 1) = (M - μ).toNat - 1 - j.val by omega]
  push_cast; ring

/-- Total sum formula for a steep circular `[μ, M]`-trapezoid with witness plateau lengths `H, L`:
`∑ t, τ t = m * μ + Δ * (H + Δ - 1)`. -/
theorem IsSteepTrapezoid.sum_eq_of_plateau {m : ℕ} [NeZero m] {μ M : ℤ} {τ : ZMod m → ℤ}
    {H L : ℕ} (hμM : μ < M) (hL : 1 ≤ L) (hm : H + L + 2 * ((M - μ).toNat - 1) = m)
    (shift : ZMod m) (rev : Bool)
    (hval : ∀ t, τ t = stdSteepTrapezoid m μ M H (if rev then -t + shift else t + shift)) :
    ∑ t : ZMod m, τ t =
      (m : ℤ) * μ + ((M - μ).toNat : ℤ) * ((H : ℤ) + ((M - μ).toNat : ℤ) - 1) := by
  set Δ := (M - μ).toNat
  have hΔ : (Δ : ℤ) = M - μ := Int.toNat_of_nonneg (by omega)
  have hmem : ∀ t : ZMod m, μ ≤ τ t ∧ τ t ≤ μ + (Δ : ℤ) := fun t ↦ by
    rw [hval t]
    have hb := stdSteepTrapezoid_mem_Icc hμM hL hm (if rev then -t + shift else t + shift); omega
  have hlayer := sum_sub_eq_sum_superlevelCard_int μ Δ τ hmem
  have hsumR : (∑ j : Fin Δ, ((superlevelCard μ τ (j.val + 1) : ℤ) : ℝ)) =
      (Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) := by
    have hs := sum_steepSuperlevel Δ (H : ℝ)
    rw [← IsSteepTrapezoid.superlevelVec_eq hμM hL hm shift rev hval] at hs
    simpa [superlevelVec_apply] using hs
  have hsumZ : ∑ j : Fin Δ, (superlevelCard μ τ (j.val + 1) : ℤ) =
      (Δ : ℤ) * ((H : ℤ) + (Δ : ℤ) - 1) := by exact_mod_cast hsumR
  have hsub_sum : ∑ t : ZMod m, (τ t - μ) = ∑ t : ZMod m, τ t - (m : ℤ) * μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsumZ, hsub_sum] at hlayer; linarith

/-- Existential summary of plateau lengths, superlevel vector, and total sum from
`IsSteepTrapezoid μ M τ`. -/
theorem IsSteepTrapezoid.exists_plateau_and_superlevel_eq {m : ℕ} [NeZero m] {μ M : ℤ}
    {τ : ZMod m → ℤ} (hτ : IsSteepTrapezoid μ M τ) :
    ∃ H L : ℕ, 1 ≤ H ∧ 1 ≤ L ∧ H + L + 2 * ((M - μ).toNat - 1) = m ∧
      (∀ j : Fin (M - μ).toNat,
        superlevelCard μ τ (j.val + 1) = H + 2 * ((M - μ).toNat - (j.val + 1))) ∧
      superlevelVec μ (M - μ).toNat τ = steepSuperlevel (M - μ).toNat (H : ℝ) ∧
      ∑ t : ZMod m, τ t =
        (m : ℤ) * μ + ((M - μ).toNat : ℤ) * ((H : ℤ) + ((M - μ).toNat : ℤ) - 1) := by
  obtain ⟨hμM, H, L, hH, hL, hm, shift, rev, hval⟩ := (isSteepTrapezoid_def μ M τ).mp hτ
  exact ⟨H, L, hH, hL, hm,
    fun j ↦ IsSteepTrapezoid.superlevelCard_eq hμM hL hm shift rev hval j,
    IsSteepTrapezoid.superlevelVec_eq hμM hL hm shift rev hval,
    IsSteepTrapezoid.sum_eq_of_plateau hμM hL hm shift rev hval⟩

end SteepTrapezoid

/-! ### 2. Layer-cake formula and superlevel majorization criterion -/

section LayerCake

/-- **Layer-cake formula:** for any `v : ZMod m → ℤ` taking values in
`[μ, μ + Δ]` and any `k ≤ m`, the `k`-prefix sum of the decreasing rearrangement of `v` equals
`k * μ + ∑ j : Fin Δ, min k (n_j(v))`. -/
theorem prefixSum_decSort_toFin_eq_layerCake {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ)
    (v : ZMod m → ℤ) (hv : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ)) {k : ℕ} (hk : k ≤ m) :
    TauCeti.prefixSum k (TauCeti.decSort (toFin (fun t ↦ (v t : ℝ)))) =
      (k : ℝ) * (μ : ℝ) + ∑ j : Fin Δ, min (k : ℝ) (superlevelVec μ Δ v j) := by
  set u : Fin m → ℤ := TauCeti.decSort (toFin v)
  have hu_anti : Antitone u := TauCeti.decSort_antitone (toFin v)
  have hcast : TauCeti.decSort (toFin (fun t ↦ (v t : ℝ))) = fun i ↦ (u i : ℝ) := by
    change TauCeti.decSort (toFin ((Int.cast : ℤ → ℝ) ∘ v)) = fun i ↦ (u i : ℝ)
    rw [toFin_comp (Int.cast : ℤ → ℝ) v]
    exact TauCeti.decSort_comp_monotone Int.cast_mono (toFin v)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (toFin v)
  have hu_bnd : ∀ i : Fin m, μ ≤ u i ∧ u i ≤ μ + (Δ : ℤ) := fun i ↦ by
    have hi : u i = v (ZMod.finEquiv m (σ i)) := by
      dsimp only [u]; rw [hσ, Function.comp_apply, toFin_apply]
    rw [hi]; exact hv _
  have hu_card (j : Fin Δ) :
      #{i : Fin m | μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i} = superlevelCard μ v (j.val + 1) := by
    rw [superlevelCard_def]
    have h1 : #{i : Fin m | μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i} =
        #{i : Fin m | μ + ((j.val + 1 : ℕ) : ℤ) ≤ toFin v i} := by
      refine Finset.card_bij (fun (i : Fin m) _ ↦ σ i) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        change μ + ((j.val + 1 : ℕ) : ℤ) ≤ (toFin v ∘ σ) i
        dsimp only [u] at hi; rwa [← hσ]
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
        dsimp only [u]; rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]; exact hi
    rw [h1]; exact Finset.card_equiv (ZMod.finEquiv m).toEquiv fun i ↦ by simp [toFin_apply]
  have hpoint (i : Fin m) : (u i : ℝ) = (μ : ℝ) +
      ∑ j : Fin Δ, (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i then (1 : ℝ) else 0) := by
    have hZ : u i = μ + ∑ j : Fin Δ, (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i then (1 : ℤ) else 0) :=
      by linarith [int_sub_eq_sum_ite (hu_bnd i)]
    have hR : (u i : ℝ) = ((μ + ∑ j : Fin Δ,
        (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      exact_mod_cast hZ
    rw [hR]; push_cast; refine congrArg ((μ : ℝ) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    split_ifs <;> simp
  rw [hcast, TauCeti.prefixSum_def]
  calc
    ∑ i : Fin m with i.val < k, (u i : ℝ)
        = ∑ i : Fin m with i.val < k,
            ((μ : ℝ) + ∑ j : Fin Δ, (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ hpoint i
    _ = (∑ i : Fin m with i.val < k, (μ : ℝ)) + ∑ j : Fin Δ, ∑ i : Fin m with i.val < k,
            (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (k : ℝ) * (μ : ℝ) + ∑ j : Fin Δ, min (k : ℝ) (superlevelVec μ Δ v j) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_fin_lt hk]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfilt : (Finset.univ.filter (fun i : Fin m ↦ i.val < k)).filter
                  (fun i : Fin m ↦ μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i) =
                Finset.univ.filter
                  (fun i : Fin m ↦ i.val < min k (superlevelCard μ v (j.val + 1))) := by
            have hge := antitone_filter_ge_eq_lt_card hu_anti (μ + ((j.val + 1 : ℕ) : ℤ))
            rw [hu_card j] at hge; ext i
            have hi := congrArg (i ∈ ·) hge
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at hi ⊢
            rw [hi, lt_min_iff]
          have hcard : (∑ i : Fin m with i.val < k,
                (if μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i then (1 : ℝ) else 0)) =
                ((#((Finset.univ.filter (fun i : Fin m ↦ i.val < k)).filter
                  (fun i : Fin m ↦ μ + ((j.val + 1 : ℕ) : ℤ) ≤ u i)) : ℕ) : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
          rw [hcard, hfilt, card_fin_lt ((min_le_left k _).trans hk), Nat.cast_min,
            superlevelVec_apply]

/-- Sum of `superlevelVec μ Δ v` equals `∑ t, (v t - μ)` whenever `∀ t, μ ≤ v t ∧ v t ≤ μ + Δ`. -/
theorem sum_superlevelVec_eq_sum_sub {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ)
    (v : ZMod m → ℤ) (hv : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ)) :
    ∑ j : Fin Δ, superlevelVec μ Δ v j = ∑ t : ZMod m, ((v t : ℝ) - (μ : ℝ)) := by
  have hR : (∑ j : Fin Δ, (superlevelCard μ v (j.val + 1) : ℝ)) =
      ∑ t : ZMod m, ((v t : ℝ) - (μ : ℝ)) := by
    exact_mod_cast (sum_sub_eq_sum_superlevelCard_int μ Δ v hv).symm
  simpa [superlevelVec_apply] using hR

/-- **Superlevel majorization criterion**: if `τ` and `v` take values in `[μ, μ + Δ]`, have equal
total sums, and `∑ j, min k (n_j(v)) ≤ ∑ j, min k (n_j(τ))` for every `k : ℕ`, then `τ ≻ v`. -/
theorem zmodMajorizes_of_sum_min_superlevelVec_le {m : ℕ} [NeZero m] (μ : ℤ) (Δ : ℕ)
    {τ v : ZMod m → ℤ}
    (hτ : ∀ t, μ ≤ τ t ∧ τ t ≤ μ + (Δ : ℤ))
    (hv : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ))
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t)
    (hmin : ∀ k : ℕ, ∑ j : Fin Δ, min (k : ℝ) (superlevelVec μ Δ v j) ≤
      ∑ j : Fin Δ, min (k : ℝ) (superlevelVec μ Δ τ j)) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) := by
  rw [zmodMajorizes_decSort_iff]
  refine ⟨fun k ↦ ?_, by exact_mod_cast hsum⟩
  rw [← TauCeti.prefixSum_min k (TauCeti.decSort (toFin (fun t ↦ (v t : ℝ)))),
    ← TauCeti.prefixSum_min k (TauCeti.decSort (toFin (fun t ↦ (τ t : ℝ))))]
  have hm : min k m ≤ m := min_le_right k m
  rw [prefixSum_decSort_toFin_eq_layerCake μ Δ v hv hm,
    prefixSum_decSort_toFin_eq_layerCake μ Δ τ hτ hm]
  linarith [hmin (min k m)]

end LayerCake

/-! ### 3. Clipping lemma -/

section Clipping

private lemma concaveOn_univ_min (c : ℝ) : ConcaveOn ℝ Set.univ (fun u : ℝ ↦ min c u) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, le_min_iff]
  constructor
  · calc a * min c u + b * min c v ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left c u) ha)
          (mul_le_mul_of_nonneg_left (min_le_left c v) hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right c u) ha)
      (mul_le_mul_of_nonneg_left (min_le_right c v) hb)

/-- **Clipping lemma:** if `y ≺ x` on `Fin Δ → ℝ`, then
`∑ i, min c (x i) ≤ ∑ i, min c (y i)` for every real `c`. -/
theorem sum_min_le_of_majorizedBy {Δ : ℕ} {x y : Fin Δ → ℝ}
    (h : TauCeti.MajorizedBy y x) (c : ℝ) :
    ∑ i : Fin Δ, min c (x i) ≤ ∑ i : Fin Δ, min c (y i) :=
  h.sum_comp_ge_of_concaveOn (concaveOn_univ_min c) (fun _ ↦ Set.mem_univ _)

end Clipping

/-! ### 4. Full-amplitude lemma -/

section FullAmplitude

/-- **Discrete two-arc IVT on `ZMod m`:** a circular Lipschitz-1 sequence `v` attaining both
`M` and `μ` attains every intermediate integer `w` (`μ < w < M`) at least twice. -/
theorem two_arc_ivt_card_ge_two {m : ℕ} [NeZero m] {v : ZMod m → ℤ}
    (hv : IsCircularLipOne v) {p q : ZMod m} {μ M : ℤ}
    (hp : v p = M) (hq : v q = μ) {w : ℤ} (hw : μ < w ∧ w < M) :
    2 ≤ #{t : ZMod m | v t = w} := by
  have hpq : p ≠ q := fun h ↦ by subst h; omega
  set d₁ := (q - p).val; set d₂ := (p - q).val
  have hd₁_pos : 0 < d₁ := ZMod.val_pos.mpr (sub_ne_zero.mpr hpq.symm)
  have hd₂_pos : 0 < d₂ := ZMod.val_pos.mpr (sub_ne_zero.mpr hpq)
  have hd₁_lt : d₁ < m := ZMod.val_lt _; have hd₂_lt : d₂ < m := ZMod.val_lt _
  have hdsum : d₁ + d₂ = m := by
    have hcast : ((d₁ + d₂ : ℕ) : ZMod m) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (d₁ + d₂) m).mp hcast
    have hm_pos : 0 < m := NeZero.pos m
    rcases c with _ | _ | c
    · omega
    · omega
    · have hc2 : 2 * m ≤ d₁ + d₂ := by rw [hc]; nlinarith
      omega
  have hlip := (isCircularLipOne_def v).mp hv
  let f₁ : ℕ → ℤ := fun k ↦ v (p + (k : ZMod m))
  have hf₁ : ∀ k, |f₁ (k + 1) - f₁ k| ≤ 1 := fun k ↦ by
    dsimp only [f₁]; rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact hlip _
  have hf₁d : f₁ d₁ < w := by
    dsimp only [f₁, d₁]; rw [ZMod.natCast_zmod_val, add_sub_cancel, hq]; exact hw.1
  obtain ⟨k₁, _, hk₁_lt, hk₁_eq⟩ := discrete_ivt_down hf₁ (by simp [f₁, hp, hw.2]) hf₁d
  let f₂ : ℕ → ℤ := fun k ↦ -v (q + (k : ZMod m))
  have hf₂ : ∀ k, |f₂ (k + 1) - f₂ k| ≤ 1 := fun k ↦ by
    dsimp only [f₂]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      show -v (q + (k : ZMod m) + 1) - -v (q + (k : ZMod m)) =
        -(v (q + (k : ZMod m) + 1) - v (q + (k : ZMod m))) by ring, abs_neg]
    exact hlip _
  have hf₂d : f₂ d₂ < -w := by
    dsimp only [f₂, d₂]; rw [ZMod.natCast_zmod_val, add_sub_cancel, hp]; linarith [hw.2]
  obtain ⟨k₂, _, hk₂_lt, hk₂_eq⟩ := discrete_ivt_down hf₂ (by simp [f₂, hq, hw.1]) hf₂d
  set t₁ := p + (k₁ : ZMod m); set t₂ := q + (k₂ : ZMod m)
  have hne : t₁ ≠ t₂ := by
    intro heq
    have hsub := congrArg (· - p) heq
    have hv1 : (t₁ - p).val = k₁ := by
      rw [show t₁ - p = (k₁ : ZMod m) by dsimp only [t₁]; ring,
        ZMod.val_natCast_of_lt (hk₁_lt.trans hd₁_lt)]
    have hv2 : (t₂ - p).val = d₁ + k₂ := by
      have h2 : t₂ - p = ((d₁ + k₂ : ℕ) : ZMod m) := by
        dsimp only [t₂, d₁]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [h2, ZMod.val_natCast_of_lt (by omega)]
    have hval := congrArg ZMod.val hsub; omega
  have hsub : ({t₁, t₂} : Finset (ZMod m)) ⊆ Finset.univ.filter (fun t : ZMod m ↦ v t = w) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl
    · exact hk₁_eq
    · dsimp only [t₂]; dsimp only [f₂] at hk₂_eq; omega
  calc 2 = ({t₁, t₂} : Finset (ZMod m)).card := (Finset.card_pair hne).symm
    _ ≤ #{t : ZMod m | v t = w} := Finset.card_le_card hsub

private lemma superlevelCard_step_ge_two {m : ℕ} [NeZero m] {v : ZMod m → ℤ}
    (hvLip : IsCircularLipOne v) {μ M : ℤ} {p q : ZMod m}
    (hp : v p = M) (hq : v q = μ) {j : ℕ} (hj : j + 1 < (M - μ).toNat) :
    superlevelCard μ v (j + 2) + 2 ≤ superlevelCard μ v (j + 1) := by
  have hstep := superlevelCard_eq_succ_add μ v (j + 1)
  rw [show j + 1 + 1 = j + 2 from rfl] at hstep
  have hcard := two_arc_ivt_card_ge_two hvLip hp hq (w := μ + ((j + 1 : ℕ) : ℤ)) (by omega)
  omega

private lemma antitone_superlevelVec_sub_steepSuperlevel {m : ℕ} [NeZero m] {v : ZMod m → ℤ}
    (hvLip : IsCircularLipOne v) {μ M : ℤ} {p q : ZMod m}
    (hp : v p = M) (hq : v q = μ) (H : ℝ) :
    Antitone (superlevelVec μ (M - μ).toNat v - steepSuperlevel (M - μ).toNat H) := by
  refine antitone_fin_of_succ_le fun i hi ↦ ?_
  simp only [Pi.sub_apply, superlevelVec_apply, steepSuperlevel_apply]
  have hcast : ((superlevelCard μ v (i + 2) : ℕ) : ℝ) + 2 ≤
      ((superlevelCard μ v (i + 1) : ℕ) : ℝ) := by
    exact_mod_cast superlevelCard_step_ge_two hvLip hp hq hi
  rw [show (M - μ).toNat - 1 - i = ((M - μ).toNat - 1 - (i + 1)) + 1 by omega]
  push_cast; linarith

private lemma superlevelVec_majorizedBy_of_full_amplitude_aux {m : ℕ} [NeZero m]
    {μ M : ℤ} {τ v : ZMod m → ℤ} (hμM : μ < M) (hτ : IsSteepTrapezoid μ M τ)
    (hvLip : IsCircularLipOne v) (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M)
    {p q : ZMod m} (hp : v p = M) (hq : v q = μ)
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t) :
    TauCeti.MajorizedBy (superlevelVec μ (M - μ).toNat τ)
      (superlevelVec μ (M - μ).toNat v) := by
  set Δ := (M - μ).toNat
  have hΔ : (Δ : ℤ) = M - μ := Int.toNat_of_nonneg (by omega)
  obtain ⟨H, L, _, _, _, _, hvecτ, _⟩ := hτ.exists_plateau_and_superlevel_eq
  rw [hvecτ]
  have hsum_vec : ∑ j : Fin Δ, steepSuperlevel Δ (H : ℝ) j =
      ∑ j : Fin Δ, superlevelVec μ Δ v j := by
    have hv' : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ) := fun t ↦ by have := hvBnd t; omega
    have hτ' : ∀ t, μ ≤ τ t ∧ τ t ≤ μ + (Δ : ℤ) := fun t ↦ by have := hτ.mem_Icc t; omega
    rw [← hvecτ, sum_superlevelVec_eq_sum_sub μ Δ τ hτ', sum_superlevelVec_eq_sum_sub μ Δ v hv']
    have hsumR : (∑ t : ZMod m, (v t : ℝ)) = ∑ t : ZMod m, (τ t : ℝ) := by exact_mod_cast hsum
    simp only [Finset.sum_sub_distrib, hsumR]
  exact majorizedBy_of_antitone_diff (steepSuperlevel_antitone Δ (H : ℝ))
    (superlevelVec_antitone μ Δ v)
    (antitone_superlevelVec_sub_steepSuperlevel hvLip hp hq (H : ℝ)) hsum_vec

/-- **Full-amplitude lemma (`\label{lem:full-amp}`, superlevel majorization):** if `v` is circular
Lipschitz-1 with values in `[μ, M]`, attains both endpoints, and has the same sum as `τ`, then
`n(τ) ≺ n(v)`. -/
theorem superlevelVec_majorizedBy_of_full_amplitude {m : ℕ} [NeZero m] {μ M : ℤ}
    {τ v : ZMod m → ℤ} (hτ : IsSteepTrapezoid μ M τ) (hvLip : IsCircularLipOne v)
    (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M) (hvM : ∃ p, v p = M) (hvμ : ∃ q, v q = μ)
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t) :
    TauCeti.MajorizedBy (superlevelVec μ (M - μ).toNat τ)
      (superlevelVec μ (M - μ).toNat v) := by
  obtain ⟨p, hp⟩ := hvM; obtain ⟨q, hq⟩ := hvμ
  exact superlevelVec_majorizedBy_of_full_amplitude_aux hτ.lt hτ hvLip hvBnd hp hq hsum

private lemma zmodMajorizes_of_full_amplitude_aux {m : ℕ} [NeZero m] {μ M : ℤ}
    {τ v : ZMod m → ℤ} (hμM : μ < M) (hτ : IsSteepTrapezoid μ M τ)
    (hvLip : IsCircularLipOne v) (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M)
    (hvM : ∃ p, v p = M) (hvμ : ∃ q, v q = μ)
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) := by
  set Δ := (M - μ).toNat
  have hΔ : (Δ : ℤ) = M - μ := Int.toNat_of_nonneg (by omega)
  obtain ⟨p, hp⟩ := hvM; obtain ⟨q, hq⟩ := hvμ
  have hmaj := superlevelVec_majorizedBy_of_full_amplitude_aux hμM hτ hvLip hvBnd hp hq hsum
  have hτ' : ∀ t, μ ≤ τ t ∧ τ t ≤ μ + (Δ : ℤ) := fun t ↦ by have := hτ.mem_Icc t; omega
  have hv' : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ) := fun t ↦ by have := hvBnd t; omega
  exact zmodMajorizes_of_sum_min_superlevelVec_le μ Δ hτ' hv' hsum
    (fun k ↦ sum_min_le_of_majorizedBy hmaj (k : ℝ))

/-- **Full-amplitude lemma:** if `v` is circular Lipschitz-1 with values in
`[μ, M]`, attains both endpoints `μ` and `M`, and has the same sum as `τ`, then `τ ≻ v`. -/
theorem zmodMajorizes_of_full_amplitude {m : ℕ} [NeZero m] {μ M : ℤ} {τ v : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) (hvLip : IsCircularLipOne v)
    (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M) (hvM : ∃ p, v p = M) (hvμ : ∃ q, v q = μ)
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) :=
  zmodMajorizes_of_full_amplitude_aux hτ.lt hτ hvLip hvBnd hvM hvμ hsum

end FullAmplitude

/-! ### 5. Padded comparison -/

section PaddedComparison

/-- The padded superlevel vector `n^♯` with `α` entries equal to `m`, `Δ'` entries
`H' + 2 * (Δ' - 1 - t)`, and the remaining entries equal to `0`. -/
def paddedSuperlevel (α Δ' Δ m : ℕ) (H' : ℝ) (j : Fin Δ) : ℝ :=
  if j.val < α then (m : ℝ)
  else if j.val < α + Δ' then H' + 2 * ((Δ' - 1 - (j.val - α) : ℕ) : ℝ)
  else 0

theorem paddedSuperlevel_def (α Δ' Δ m : ℕ) (H' : ℝ) :
    paddedSuperlevel α Δ' Δ m H' = fun j : Fin Δ ↦
      if j.val < α then (m : ℝ)
      else if j.val < α + Δ' then H' + 2 * ((Δ' - 1 - (j.val - α) : ℕ) : ℝ)
      else 0 := rfl

@[simp, grind =]
theorem paddedSuperlevel_apply (α Δ' Δ m : ℕ) (H' : ℝ) (j : Fin Δ) :
    paddedSuperlevel α Δ' Δ m H' j =
      if j.val < α then (m : ℝ)
      else if j.val < α + Δ' then H' + 2 * ((Δ' - 1 - (j.val - α) : ℕ) : ℝ)
      else 0 := rfl

private lemma paddedSuperlevel_eq_padBlock (α Δ' Δ m : ℕ) (H' : ℝ) :
    paddedSuperlevel α Δ' Δ m H' = padBlock α Δ' Δ (m : ℝ) 0 (steepSuperlevel Δ' H') := by
  ext j; rw [paddedSuperlevel_apply]; dsimp only [padBlock, steepSuperlevel]; split_ifs <;> rfl

/-- `paddedSuperlevel` is antitone when `0 ≤ H'` and `H' + 2 * (Δ' - 1) ≤ m`. -/
theorem paddedSuperlevel_antitone {α Δ' β Δ m : ℕ} (hΔ : α + Δ' + β = Δ)
    {H' : ℝ} (hH'_nonneg : 0 ≤ H') (hH'_le : H' + 2 * ((Δ' : ℝ) - 1) ≤ (m : ℝ)) :
    Antitone (paddedSuperlevel α Δ' Δ m H') := by
  rw [paddedSuperlevel_eq_padBlock]
  exact padBlock_antitone hΔ (Nat.cast_nonneg m) (steepSuperlevel_antitone Δ' H')
    (fun i ↦ steepSuperlevel_mem_Icc hH'_nonneg hH'_le i)

private lemma prefixSum_paddedSuperlevel_mid {α Δ' β Δ H m t : ℕ}
    (hΔ' : 1 ≤ Δ') (hΔ : α + Δ' + β = Δ) (ht : t ≤ Δ') {H' : ℝ}
    (hH'_eq : H' = ((Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) - (m : ℝ) * (α : ℝ)) / (Δ' : ℝ) -
      (Δ' : ℝ) + 1) :
    TauCeti.prefixSum (α + t) (paddedSuperlevel α Δ' Δ m H') =
      (α : ℝ) * (m : ℝ) +
        (t : ℝ) * ((Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) - (m : ℝ) * (α : ℝ)) / (Δ' : ℝ) +
        (t : ℝ) * (Δ' : ℝ) - (t : ℝ) ^ 2 := by
  rw [paddedSuperlevel_eq_padBlock, prefixSum_padBlock_mid hΔ _ ht,
    prefixSum_steepSuperlevel H' ht, hH'_eq]
  have hΔ'0 : (Δ' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- **Algebraic identity `\label{eq:E}`:** exact polynomial expression for
`Δ' * (P^♯(α + t) - P^τ(α + t))`. -/
theorem paddedSuperlevel_prefixSum_sub_eq {α Δ' β Δ H L m t : ℕ}
    (hΔ' : 1 ≤ Δ') (hΔ : α + Δ' + β = Δ) (hm : H + L + 2 * (Δ - 1) = m) (ht : t ≤ Δ')
    {H' : ℝ}
    (hH'_eq : H' = ((Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) - (m : ℝ) * (α : ℝ)) / (Δ' : ℝ) -
      (Δ' : ℝ) + 1) :
    (Δ' : ℝ) *
        (TauCeti.prefixSum (α + t) (paddedSuperlevel α Δ' Δ m H') -
          TauCeti.prefixSum (α + t) (steepSuperlevel Δ (H : ℝ))) =
      (H : ℝ) * (t : ℝ) * (β : ℝ) + (L : ℝ) * (α : ℝ) * ((Δ' : ℝ) - (t : ℝ)) +
        (t : ℝ) * (β : ℝ) * ((β : ℝ) - 1) +
        (α : ℝ) * (1 - (α : ℝ)) * ((t : ℝ) - (Δ' : ℝ)) := by
  have hmR : (m : ℝ) = (H : ℝ) + (L : ℝ) + 2 * ((Δ : ℝ) - 1) := by
    rw [← hm]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
  have hΔR : (Δ : ℝ) = (α : ℝ) + (Δ' : ℝ) + (β : ℝ) := by exact_mod_cast hΔ.symm
  rw [prefixSum_paddedSuperlevel_mid hΔ' hΔ ht hH'_eq,
    prefixSum_steepSuperlevel (H : ℝ) (by omega : α + t ≤ Δ)]
  have hΔ'0 : (Δ' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hmR, hΔR]; push_cast; field_simp; ring

/-- **Padded comparison lemma:** `steepSuperlevel Δ H` is majorized by
`paddedSuperlevel α Δ' Δ m H'`. -/
theorem steepSuperlevel_majorizedBy_paddedSuperlevel
    {α Δ' β Δ H L m : ℕ} (hΔ' : 1 ≤ Δ') (hΔ : α + Δ' + β = Δ)
    (hH : 1 ≤ H) (hL : 1 ≤ L) (hm : H + L + 2 * (Δ - 1) = m) {H' : ℝ}
    (hH'_eq : H' = ((Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) - (m : ℝ) * (α : ℝ)) / (Δ' : ℝ) -
      (Δ' : ℝ) + 1)
    (hH'_nonneg : 0 ≤ H') (hH'_le : H' + 2 * ((Δ' : ℝ) - 1) ≤ (m : ℝ)) :
    TauCeti.MajorizedBy (steepSuperlevel Δ (H : ℝ)) (paddedSuperlevel α Δ' Δ m H') := by
  have hanti_τ := steepSuperlevel_antitone Δ (H : ℝ)
  have hanti_sharp := paddedSuperlevel_antitone hΔ hH'_nonneg hH'_le
  have hΔ'0 : (Δ' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsteep_sum : ∑ i : Fin Δ', steepSuperlevel Δ' H' i =
      (Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) - (m : ℝ) * (α : ℝ) := by
    rw [sum_steepSuperlevel, hH'_eq]; field_simp; ring
  have hsum : ∑ j : Fin Δ, steepSuperlevel Δ (H : ℝ) j =
      ∑ j : Fin Δ, paddedSuperlevel α Δ' Δ m H' j := by
    rw [sum_steepSuperlevel, paddedSuperlevel_eq_padBlock,
      ← TauCeti.prefixSum_of_le (k := Δ) le_rfl (padBlock α Δ' Δ (m : ℝ) 0 (steepSuperlevel Δ' H')),
      prefixSum_padBlock_ge_right hΔ (steepSuperlevel Δ' H') (p := Δ) (by omega) le_rfl, hsteep_sum]
    ring
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone hanti_τ,
    TauCeti.decSort_eq_self_of_antitone hanti_sharp,
    ← TauCeti.prefixSum_min k (steepSuperlevel Δ (H : ℝ)),
    ← TauCeti.prefixSum_min k (paddedSuperlevel α Δ' Δ m H')]
  set p := min k Δ; have hp : p ≤ Δ := min_le_right k Δ
  by_cases hp1 : p ≤ α
  · rw [paddedSuperlevel_eq_padBlock, prefixSum_padBlock_le_left hΔ _ hp1,
      prefixSum_steepSuperlevel (H : ℝ) hp]
    have hmR : (m : ℝ) = (H : ℝ) + (L : ℝ) + 2 * ((Δ : ℝ) - 1) := by
      rw [← hm]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  · by_cases hp2 : α + Δ' ≤ p
    · rw [paddedSuperlevel_eq_padBlock, prefixSum_padBlock_ge_right hΔ _ hp2 hp, hsteep_sum]
      have hsharp_val : (α : ℝ) * (m : ℝ) +
          ((Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1) - (m : ℝ) * (α : ℝ)) +
          ((p - (α + Δ') : ℕ) : ℝ) * 0 = ∑ j : Fin Δ, steepSuperlevel Δ (H : ℝ) j := by
        rw [sum_steepSuperlevel]; ring
      rw [hsharp_val, ← TauCeti.prefixSum_of_le (k := Δ) le_rfl (steepSuperlevel Δ (H : ℝ))]
      exact TauCeti.monotone_prefixSum (fun j ↦ by rw [steepSuperlevel_apply]; positivity) hp
    · obtain ⟨t, hpt⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hp1)
      have ht : t ≤ Δ' := by omega
      have hE := paddedSuperlevel_prefixSum_sub_eq hΔ' hΔ hm ht hH'_eq
      have hΔ'_pos : (0 : ℝ) < (Δ' : ℝ) := by exact_mod_cast (by omega : 0 < Δ')
      have hsub : 0 ≤ (Δ' : ℝ) - (t : ℝ) := sub_nonneg.mpr (by exact_mod_cast ht)
      have hterm1 : 0 ≤ (H : ℝ) * (t : ℝ) * (β : ℝ) := by positivity
      have hterm2 : 0 ≤ (L : ℝ) * (α : ℝ) * ((Δ' : ℝ) - (t : ℝ)) := by positivity
      have hterm3 : 0 ≤ (t : ℝ) * (β : ℝ) * ((β : ℝ) - 1) := by
        rcases β with _ | β
        · simp
        · push_cast; rw [add_sub_cancel_right]; positivity
      have hterm4 : 0 ≤ (α : ℝ) * (1 - (α : ℝ)) * ((t : ℝ) - (Δ' : ℝ)) := by
        rcases α with _ | _ | α
        · simp
        · simp
        · rw [show ((α + 1 + 1 : ℕ) : ℝ) * (1 - ((α + 1 + 1 : ℕ) : ℝ)) *
              ((t : ℝ) - (Δ' : ℝ)) =
              ((α : ℝ) + 2) * ((α : ℝ) + 1) * ((Δ' : ℝ) - (t : ℝ)) by push_cast; ring]
          positivity
      rw [hpt]; nlinarith

end PaddedComparison

/-! ### 6. Smaller box lemma -/

section SmallerBox

private lemma zmodMajorizes_const {m : ℕ} [NeZero m] {u : ZMod m → ℝ} {c : ℝ}
    (hsum : ∑ t : ZMod m, u t = (m : ℝ) * c) :
    ZModMajorizes u (fun _ ↦ c) := by
  rw [zmodMajorizes_decSort_iff]
  have hconst_sum : ∑ _t : ZMod m, c = ∑ t : ZMod m, u t := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum]
  refine ⟨fun k ↦ ?_, hconst_sum⟩
  have hanti_c : Antitone (fun _ : Fin m ↦ c) := fun _ _ _ ↦ le_rfl
  have hanti_u : Antitone (TauCeti.decSort (toFin u)) := TauCeti.decSort_antitone (toFin u)
  have hdiff : Antitone (TauCeti.decSort (toFin u) - fun _ : Fin m ↦ c) := fun i j hij ↦ by
    simp only [Pi.sub_apply]; linarith [hanti_u hij]
  have hsum_fin : ∑ _i : Fin m, c = ∑ i : Fin m, TauCeti.decSort (toFin u) i := by
    rw [TauCeti.sum_decSort, sum_toFin, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum]
  have hmaj := majorizedBy_of_antitone_diff hanti_c hanti_u hdiff hsum_fin
  have hsub := TauCeti.weaklySubmajorizedBy_def.mp hmaj.weaklySubmajorizedBy k
  have htoFin : toFin (fun _ : ZMod m ↦ c) = fun _ : Fin m ↦ c := rfl
  rwa [← htoFin, TauCeti.decSort_decSort] at hsub

private lemma superlevelCard_bounds_of_attains {m : ℕ} [NeZero m] {v : ZMod m → ℤ}
    (hvLip : IsCircularLipOne v) {μ' M' : ℤ} (hμ'M' : μ' < M')
    {p q : ZMod m} (hp : v p = M') (hq : v q = μ') :
    ∀ j : Fin (M' - μ').toNat,
      1 + 2 * ((M' - μ').toNat - 1 - j.val) ≤ superlevelCard μ' v (j.val + 1) ∧
        superlevelCard μ' v (j.val + 1) + 2 * j.val ≤ m - 1 := by
  set Δ' := (M' - μ').toNat
  have hΔ' : (Δ' : ℤ) = M' - μ' := Int.toNat_of_nonneg (by omega)
  have htop : 1 ≤ superlevelCard μ' v Δ' := by
    rw [superlevelCard_def]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega⟩⟩
  have hbot : superlevelCard μ' v 1 ≤ m - 1 := by
    rw [superlevelCard_def]
    have hsub : Finset.univ.filter (fun t : ZMod m ↦ μ' + (1 : ℕ) ≤ v t) ⊆
        Finset.univ.erase q := fun t ht ↦
      Finset.mem_erase.mpr ⟨fun hqeq ↦ by
        have := (Finset.mem_filter.mp ht).2; subst hqeq; omega, Finset.mem_univ t⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, ZMod.card] at hle
  have hlo : ∀ r : ℕ, r < Δ' → 1 + 2 * (Δ' - 1 - r) ≤ superlevelCard μ' v (r + 1) := by
    intro r hr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show r ≤ Δ' - 1 by omega)
    induction d generalizing r with
    | zero => rw [show r + 1 = Δ' by omega, show Δ' - 1 - r = 0 by omega]; simpa using htop
    | succ d ih =>
      have hstep := superlevelCard_step_ge_two hvLip hp hq (j := r) (by omega)
      have ih' := ih (r + 1) (by omega) (by omega)
      rw [show r + 1 + 1 = r + 2 from rfl] at ih'; omega
  have hhi : ∀ r : ℕ, r < Δ' → superlevelCard μ' v (r + 1) + 2 * r ≤ m - 1 := by
    intro r hr
    induction r with
    | zero => simpa using hbot
    | succ r ih =>
      have hstep := superlevelCard_step_ge_two hvLip hp hq (j := r) (by omega)
      have ih' := ih (by omega); rw [show r + 1 + 1 = r + 2 from rfl]; omega
  exact fun j ↦ ⟨hlo j.val j.isLt, hhi j.val j.isLt⟩

private lemma zmodMajorizes_of_smaller_box_aux {m : ℕ} [NeZero m] {μ M : ℤ}
    {τ v : ZMod m → ℤ} (hμM : μ < M) (hτ : IsSteepTrapezoid μ M τ)
    (hvLip : IsCircularLipOne v) (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M)
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t)
    (hstrict : ¬ (∃ p, v p = M) ∨ ¬ (∃ q, v q = μ)) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) := by
  let S : Finset ℤ := Finset.univ.image v
  have hne : S.Nonempty := Finset.univ_nonempty.image v
  set μ' := S.min' hne; set M' := S.max' hne
  have hv_loc (t : ZMod m) : μ' ≤ v t ∧ v t ≤ M' :=
    ⟨S.min'_le _ (Finset.mem_image_of_mem v (Finset.mem_univ t)),
     S.le_max' _ (Finset.mem_image_of_mem v (Finset.mem_univ t))⟩
  obtain ⟨q, hq⟩ : ∃ q, v q = μ' := by simpa [S] using S.min'_mem hne
  obtain ⟨p, hp⟩ : ∃ p, v p = M' := by simpa [S] using S.max'_mem hne
  have hμ_le : μ ≤ μ' := (hvBnd q).1.trans_eq hq
  have hM_le : M' ≤ M := hp ▸ (hvBnd p).2
  have hμ'_le_M' : μ' ≤ M' := hq ▸ hp ▸ (hv_loc q).2
  have hbox_strict : μ < μ' ∨ M' < M := by
    rcases hstrict with hnoM | hnoμ
    · exact Or.inr (lt_of_le_of_ne hM_le fun heq ↦ hnoM ⟨p, hp.trans heq⟩)
    · exact Or.inl (lt_of_le_of_ne hμ_le fun heq ↦ hnoμ ⟨q, hq.trans heq.symm⟩)
  rcases eq_or_lt_of_le hμ'_le_M' with hconst | hμ'M'
  · have hv_const : ∀ t : ZMod m, v t = μ' := fun t ↦ by have := hv_loc t; omega
    have hsumR : ∑ t : ZMod m, (τ t : ℝ) = (m : ℝ) * (μ' : ℝ) := by
      have h1 : ∑ t : ZMod m, (v t : ℝ) = ∑ t : ZMod m, (τ t : ℝ) := by exact_mod_cast hsum
      have h2 : ∑ t : ZMod m, (v t : ℝ) = (m : ℝ) * (μ' : ℝ) := by
        simp_rw [hv_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      linarith
    rw [show (fun t : ZMod m ↦ (v t : ℝ)) = fun _ ↦ (μ' : ℝ) from by ext t; rw [hv_const t]]
    exact zmodMajorizes_const hsumR
  · set Δ := (M - μ).toNat; set Δ' := (M' - μ').toNat
    set α := (μ' - μ).toNat; set β := (M - M').toNat
    have hΔ' : 1 ≤ Δ' := by dsimp only [Δ']; omega
    have hΔ : α + Δ' + β = Δ := by dsimp only [α, Δ', β, Δ]; omega
    obtain ⟨H, L, hH, hL, hm, _, hvecτ, _⟩ := hτ.exists_plateau_and_superlevel_eq
    set Q : ℝ := (Δ : ℝ) * ((H : ℝ) + (Δ : ℝ) - 1)
    set Q' : ℝ := Q - (m : ℝ) * (α : ℝ); set H' : ℝ := Q' / (Δ' : ℝ) - (Δ' : ℝ) + 1
    have hαZ : (μ' : ℤ) = μ + (α : ℤ) := by dsimp only [α]; omega
    have hv_loc' : ∀ t, μ' ≤ v t ∧ v t ≤ μ' + (Δ' : ℤ) := fun t ↦ by have := hv_loc t; omega
    have hτ_bnd : ∀ t, μ ≤ τ t ∧ τ t ≤ μ + (Δ : ℤ) := fun t ↦ by
      have := hτ.mem_Icc t; omega
    have hv_bnd : ∀ t, μ ≤ v t ∧ v t ≤ μ + (Δ : ℤ) := fun t ↦ by have := hvBnd t; omega
    have hsum_τ : ∑ t : ZMod m, (τ t : ℝ) = (m : ℝ) * (μ : ℝ) + Q := by
      have hsub := sum_superlevelVec_eq_sum_sub μ Δ τ hτ_bnd
      rw [hvecτ, sum_steepSuperlevel, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsub; linarith
    have hsum_loc : ∑ j : Fin Δ', superlevelVec μ' Δ' v j = Q' := by
      rw [sum_superlevelVec_eq_sum_sub μ' Δ' v hv_loc']
      have hsumR : ∑ t : ZMod m, (v t : ℝ) = ∑ t : ZMod m, (τ t : ℝ) := by exact_mod_cast hsum
      have hαR : (μ' : ℝ) = (μ : ℝ) + (α : ℝ) := by exact_mod_cast hαZ
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, hsumR, hsum_τ, hαR]
      dsimp only [Q']; ring
    have hcard_bnds := superlevelCard_bounds_of_attains hvLip hμ'M' hp hq
    have hQ'_lo : (Δ' : ℝ) ^ 2 ≤ Q' := by
      have hsum_le : ∑ j : Fin Δ', ((1 : ℝ) + 2 * ((Δ' - 1 - j.val : ℕ) : ℝ)) ≤
          ∑ j : Fin Δ', superlevelVec μ' Δ' v j :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [superlevelVec_apply]; exact_mod_cast (hcard_bnds j).1
      have hs := sum_steepSuperlevel Δ' 1
      simp only [steepSuperlevel_apply] at hs; linarith
    have hQ'_hi : Q' ≤ (Δ' : ℝ) * ((m : ℝ) - (Δ' : ℝ)) := by
      have hsum_ge : ∑ j : Fin Δ', superlevelVec μ' Δ' v j ≤
          ∑ j : Fin Δ', ((m : ℝ) - 1 - 2 * (j.val : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [superlevelVec_apply]
          have hcast : ((superlevelCard μ' v (j.val + 1) + 2 * j.val : ℕ) : ℝ) ≤
              ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hcard_bnds j).2
          rw [Nat.cast_sub hτ.one_le, Nat.cast_one] at hcast; push_cast at hcast; linarith
      have hsum_eval : ∑ j : Fin Δ', ((m : ℝ) - 1 - 2 * (j.val : ℝ)) =
          (Δ' : ℝ) * ((m : ℝ) - (Δ' : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (m : ℝ) - 1 - 2 * (j : ℝ)),
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, two_mul_sum_range_cast]
        ring
      linarith
    have hΔ'_pos : (0 : ℝ) < (Δ' : ℝ) := by exact_mod_cast (by omega : 0 < Δ')
    have hH'_nonneg : 0 ≤ H' := by
      have hdiv_lo : (Δ' : ℝ) ≤ Q' / (Δ' : ℝ) := (le_div_iff₀ hΔ'_pos).mpr (by nlinarith)
      dsimp only [H']; linarith
    have hH'_le : H' + 2 * ((Δ' : ℝ) - 1) ≤ (m : ℝ) := by
      have hdiv_hi : Q' / (Δ' : ℝ) ≤ (m : ℝ) - (Δ' : ℝ) := (div_le_iff₀ hΔ'_pos).mpr (by linarith)
      dsimp only [H']; linarith
    have hsum_sharp_loc : ∑ j : Fin Δ', steepSuperlevel Δ' H' j = Q' := by
      rw [sum_steepSuperlevel]; dsimp only [H']; have hΔ'0 : (Δ' : ℝ) ≠ 0 := hΔ'_pos.ne'
      field_simp; ring
    have hmaj_loc : TauCeti.MajorizedBy (steepSuperlevel Δ' H') (superlevelVec μ' Δ' v) :=
      majorizedBy_of_antitone_diff (steepSuperlevel_antitone Δ' H') (superlevelVec_antitone μ' Δ' v)
        (antitone_superlevelVec_sub_steepSuperlevel hvLip hp hq H')
        (hsum_sharp_loc.trans hsum_loc.symm)
    have hbnd_loc : ∀ i : Fin Δ',
        0 ≤ superlevelVec μ' Δ' v i ∧ superlevelVec μ' Δ' v i ≤ (m : ℝ) := fun i ↦
      ⟨by rw [superlevelVec_apply]; exact Nat.cast_nonneg _, superlevelVec_le_card μ' Δ' v i⟩
    have hmaj_pad :
        TauCeti.MajorizedBy (paddedSuperlevel α Δ' Δ m H')
          (padBlock α Δ' Δ (m : ℝ) 0 (superlevelVec μ' Δ' v)) := by
      rw [paddedSuperlevel_eq_padBlock]
      exact majorizedBy_padBlock hΔ (Nat.cast_nonneg m) (steepSuperlevel_antitone Δ' H')
        (superlevelVec_antitone μ' Δ' v)
        (fun i ↦ steepSuperlevel_mem_Icc hH'_nonneg (by linarith) i) hbnd_loc hmaj_loc
    have hpad_eq : padBlock α Δ' Δ (m : ℝ) 0 (superlevelVec μ' Δ' v) =
        superlevelVec μ Δ v := by
      ext j; rw [superlevelVec_apply]; dsimp only [padBlock]
      split_ifs with hj1 hj2
      · have hAll : Finset.univ.filter (fun t : ZMod m ↦ μ + ((j.val + 1 : ℕ) : ℤ) ≤ v t) =
            Finset.univ := by rw [Finset.filter_eq_self]; intro t _; have := hv_loc t; omega
        rw [superlevelCard_def, hAll, Finset.card_univ, ZMod.card]
      · rw [superlevelVec_apply, show j.val + 1 = α + (j.val - α + 1) by omega,
          superlevelCard_add μ v α (j.val - α + 1), ← hαZ]
      · have hEmpty : Finset.univ.filter (fun t : ZMod m ↦ μ + ((j.val + 1 : ℕ) : ℤ) ≤ v t) =
            ∅ := by rw [Finset.filter_eq_empty_iff]; intro t _; have := hv_loc t; omega
        rw [superlevelCard_def, hEmpty, Finset.card_empty, Nat.cast_zero]
    rw [hpad_eq] at hmaj_pad
    have hmaj_top := steepSuperlevel_majorizedBy_paddedSuperlevel hΔ' hΔ hH hL hm
      (H' := H') rfl hH'_nonneg hH'_le
    have hmaj_all : TauCeti.MajorizedBy (superlevelVec μ Δ τ) (superlevelVec μ Δ v) := by
      rw [hvecτ]; exact hmaj_top.trans hmaj_pad
    exact zmodMajorizes_of_sum_min_superlevelVec_le μ Δ hτ_bnd hv_bnd hsum
      (fun k ↦ sum_min_le_of_majorizedBy hmaj_all (k : ℝ))

/-- **Smaller box lemma:** if `v` is circular Lipschitz-1 with values
in `[μ, M]`, has the same sum as `τ`, and fails to attain at least one endpoint `μ` or `M`, then
`τ ≻ v`. -/
theorem zmodMajorizes_of_smaller_box {m : ℕ} [NeZero m] {μ M : ℤ} {τ v : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) (hvLip : IsCircularLipOne v)
    (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M) (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t)
    (hstrict : ¬ (∃ p, v p = M) ∨ ¬ (∃ q, v q = μ)) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) :=
  zmodMajorizes_of_smaller_box_aux hτ.lt hτ hvLip hvBnd hsum hstrict

/-- **Smaller box lemma (`\label{lem:smaller-box}`, strict interval inclusion form):** if
`[min v, max v] ⊊ [μ, M]` and `∑ v = ∑ τ`, then `τ ≻ v`. -/
theorem zmodMajorizes_of_ssubset_box {m : ℕ} [NeZero m] {μ M : ℤ} {τ v : ZMod m → ℤ}
    (hτ : IsSteepTrapezoid μ M τ) (hvLip : IsCircularLipOne v)
    (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t)
    (hsub : Set.Icc ((Finset.univ.image v).min' (Finset.univ_nonempty.image v))
      ((Finset.univ.image v).max' (Finset.univ_nonempty.image v)) ⊂ Set.Icc μ M) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) := by
  let S : Finset ℤ := Finset.univ.image v
  have hne : S.Nonempty := Finset.univ_nonempty.image v
  obtain ⟨q, hq⟩ : ∃ q, v q = S.min' hne := by simpa [S] using S.min'_mem hne
  have hmin_le_max : S.min' hne ≤ S.max' hne :=
    hq ▸ S.le_max' (v q) (Finset.mem_image_of_mem v (Finset.mem_univ q))
  have hsub_le : μ ≤ S.min' hne ∧ S.max' hne ≤ M :=
    (Set.Icc_subset_Icc_iff hmin_le_max).mp hsub.subset
  have hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M := fun t ↦
    ⟨hsub_le.1.trans (S.min'_le _ (Finset.mem_image_of_mem v (Finset.mem_univ t))),
      (S.le_max' _ (Finset.mem_image_of_mem v (Finset.mem_univ t))).trans hsub_le.2⟩
  have hstrict : ¬ (∃ p₀, v p₀ = M) ∨ ¬ (∃ q₀, v q₀ = μ) := by
    by_contra hboth; push Not at hboth; rcases hboth with ⟨⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩
    have hle1 : S.min' hne ≤ μ := hq₀ ▸ S.min'_le _ (Finset.mem_image_of_mem v (Finset.mem_univ q₀))
    have hle2 : M ≤ S.max' hne := hp₀ ▸ S.le_max' _ (Finset.mem_image_of_mem v (Finset.mem_univ p₀))
    exact hsub.ne (by rw [le_antisymm hle1 hsub_le.1, le_antisymm hsub_le.2 hle2])
  exact zmodMajorizes_of_smaller_box hτ hvLip hvBnd hsum hstrict

end SmallerBox

/-! ### 7. Lipschitz isoperimetry -/

section LipschitzIsoperimetry

/-- **Lipschitz isoperimetry:** among all circular Lipschitz-1 integer sequences
`v : ZMod m → ℤ` with values in `[μ, M]` and the same total sum as a steep circular
`[μ, M]`-trapezoid `τ`, `τ` majorizes `v`. -/
theorem lipschitz_isoperimetry {m : ℕ} [NeZero m] {μ M : ℤ} {τ v : ZMod m → ℤ}
    (hμM : μ < M) (hτ : IsSteepTrapezoid μ M τ) (hvLip : IsCircularLipOne v)
    (hvBnd : ∀ t, μ ≤ v t ∧ v t ≤ M) (hsum : ∑ t : ZMod m, v t = ∑ t : ZMod m, τ t) :
    ZModMajorizes (fun t ↦ (τ t : ℝ)) (fun t ↦ (v t : ℝ)) := by
  by_cases hfull : (∃ p, v p = M) ∧ (∃ q, v q = μ)
  · exact zmodMajorizes_of_full_amplitude_aux hμM hτ hvLip hvBnd hfull.1 hfull.2 hsum
  · exact zmodMajorizes_of_smaller_box_aux hμM hτ hvLip hvBnd hsum (not_and_or.mp hfull)

end LipschitzIsoperimetry

end CyclicProduct
