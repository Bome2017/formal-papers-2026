module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.HoeffdingSampling
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Sharpness of Linear Hereditary Quasirandomness

Counting-to-hereditary bridge, elementary telescoping power difference bounds, and asymptotic
sharpness of the constant `(m p^{m-1})^{-1}` via perturbed random graphs `G(n_j, p + t_j)`
(`prop:sharpness` in Section 6) from Jun Yue's *"Linear hereditary quasirandomness"*
(`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».abs_hereditaryCountWith_div_sub_weightedHomDensity_le`: Uniform
  conversion from `hereditaryCountWith mode G H S / n^r` to `weightedHomDensityConst`.
* `Papers.«arxiv-2610.39317».weightedHomDensityConst_const_indicator`: Exact weighted
  homomorphism density of a constant graphon on a subset indicator.
* `Papers.«arxiv-2610.39317».pow_sub_pow_bounds`: Elementary telescoping power difference
  bounds `m b^{m-1}(a - b) ≤ a^m - b^m ≤ m a^{m-1}(a - b)` for `0 ≤ b ≤ a`.
* `Papers.«arxiv-2610.39317».proposition_sharpness`: Asymptotic sharpness (`prop:sharpness`)
  of linear hereditary quasirandomness under both injective and homomorphism counts.

## Source correspondence

Proposition `prop:sharpness` in Section 6 of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section HereditaryCountBridge

private lemma card_noninjective_fun_le {U V : Type*} [Fintype U] [Fintype V] [Nonempty V] :
    (Nat.card {x : U → V // ¬ Function.Injective x} : ℝ) ≤
      (Nat.choose (Fintype.card U) 2 : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card U - 1) := by
  classical
  let r : ℕ := Fintype.card U
  let n : ℕ := Fintype.card V
  have hsub : (Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x) ⊆
      (Finset.univ.filter (fun P : Finset U ↦ P.card = 2)).biUnion
        fun P ↦ Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Function.Injective] at hx
    push Not at hx
    rcases hx with ⟨u, v, huv_eq, huv_ne⟩
    refine Finset.mem_biUnion.mpr ⟨{u, v},
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv_ne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb ↦ ?_⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact huv_eq | exact huv_eq.symm
  have hnat : Nat.card {x : U → V // ¬ Function.Injective x} =
      (Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hnat]
  calc ((Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card : ℝ)
      ≤ (((Finset.univ.filter fun P : Finset U ↦ P.card = 2).biUnion
          fun P ↦ Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ P ∈ Finset.univ.filter (fun P : Finset U ↦ P.card = 2),
          ((Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ Finset.univ.filter (fun P : Finset U ↦ P.card = 2), (n : ℝ) ^ (r - 1) := by
        refine Finset.sum_le_sum fun P hP ↦ ?_
        have hP2 : P.card = 2 := (Finset.mem_filter.mp hP).2
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        have heq_card : (Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card ≤
            n ^ (r - 1) := by
          have hmap : (Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card ≤
              Fintype.card ({u : U // u ∉ P} ⊕ Unit → V) := by
            rw [← Fintype.card_coe]
            refine Fintype.card_le_of_injective
              (fun x s ↦ match s with
                | Sum.inl u => x.1 u.1
                | Sum.inr () => x.1 u₀) fun x₁ x₂ h ↦ ?_
            apply Subtype.ext
            ext u
            by_cases hu : u ∈ P
            · exact ((Finset.mem_filter.mp x₁.2).2 u hu u₀ hu₀).trans
                ((congr_fun h (Sum.inr ())).trans
                  ((Finset.mem_filter.mp x₂.2).2 u hu u₀ hu₀).symm)
            · exact congr_fun h (Sum.inl ⟨u, hu⟩)
          calc (Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card
              ≤ n ^ (Fintype.card ({u : U // u ∉ P} ⊕ Unit)) := by
                rw [Fintype.card_fun] at hmap
                simpa [n] using hmap
            _ ≤ n ^ (r - 1) := by
                apply Nat.pow_le_pow_right Fintype.card_pos
                have hsplit : Fintype.card {u : U // u ∉ P} + P.card = r := by
                  have hcompl : Fintype.card {u : U // u ∉ P} = (Finset.univ \ P).card := by
                    rw [← Fintype.card_coe]
                    refine Fintype.card_congr
                      { toFun := fun u ↦ ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩
                        invFun := fun u ↦ ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩
                        left_inv := fun ⟨_, _⟩ ↦ rfl
                        right_inv := fun ⟨_, _⟩ ↦ rfl }
                  rw [hcompl, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P),
                    Finset.card_univ]
                rw [Fintype.card_sum, Fintype.card_unit]
                omega
        exact_mod_cast heq_card
    _ = (Nat.choose r 2 : ℝ) * (n : ℝ) ^ (r - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_eq : (Finset.univ.filter fun P : Finset U ↦ P.card = 2) =
            Finset.univ.powersetCard 2 := by ext P; simp
        rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ]

/-- Uniform counting-to-hereditary error bound comparing `hereditaryCountWith mode G H S / n^r`
against `weightedHomDensityConst` of a target graphon `K` on `(S : Set V).indicator 1`. -/
theorem abs_hereditaryCountWith_div_sub_weightedHomDensity_le
    {U V : Type*} [Fintype U] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] (mode : CountingMode) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Graphon V (uniformOn Set.univ))
    (S : Finset V) :
    |(hereditaryCountWith mode G H S : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card U -
        weightedHomDensityConst (uniformOn Set.univ) H K ((S : Set V).indicator 1)| ≤
      4 * (H.edgeFinset.card : ℝ) *
          cutNorm (uniformOn Set.univ) ((adjGraphon G).toSymmKernel - K.toSymmKernel) +
        (Nat.choose (Fintype.card U) 2 : ℝ) / (Fintype.card V : ℝ) := by
  classical
  set μ : Measure V := uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set r : ℕ := Fintype.card U
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
  have hμ_sing : ∀ x : V, μ.real {x} = (n : ℝ)⁻¹ := fun x ↦ by
    simp [μ, Measure.real, uniformOn_univ, n]
  have h_pi_univ : ∀ (g : (U → V) → ℝ),
      ∫ x : U → V, g x ∂(Measure.pi fun _ : U ↦ μ) =
        ((n : ℝ) ^ r)⁻¹ * ∑ x : U → V, g x := fun g ↦ by
    rw [integral_fintype Integrable.of_finite]
    have hmeasure_pi : ∀ x : U → V, (Measure.pi fun _ : U ↦ μ).real {x} = ((n : ℝ) ^ r)⁻¹ := by
      intro x
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      simp_rw [← Measure.real_def, hμ_sing, Finset.prod_const, Finset.card_univ, inv_pow, r]
    simp_rw [hmeasure_pi, smul_eq_mul, ← Finset.mul_sum]
  have h_t_hom : (n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G)
      ((S : Set V).indicator 1) = (hereditaryCountWith .homomorphism G H S : ℝ) := by
    rw [weightedHomDensityConst_def, weightedHomDensity_def, h_pi_univ,
      ← mul_assoc, mul_inv_cancel₀ hnr_pos.ne', one_mul]
    have hedge : ∀ x : U → V,
        (∏ e ∈ H.edgeFinset, kernelEdgeFactor (adjGraphon G) x e) =
          if (∀ u v, H.Adj u v → G.Adj (x u) (x v)) then 1 else 0 := fun x ↦ by
      split_ifs with hhom
      · refine Finset.prod_eq_one fun e he ↦ ?_
        rcases e with ⟨u, v⟩
        rw [SimpleGraph.mem_edgeFinset] at he
        rw [kernelEdgeFactor_mk_of_symm (fun a b ↦ (adjGraphon G).symm a b), adjGraphon_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (hhom u v he) h
      · push Not at hhom
        rcases hhom with ⟨u, v, huv, hnot⟩
        have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
        refine Finset.prod_eq_zero hmem ?_
        rw [kernelEdgeFactor_mk_of_symm (fun a b ↦ (adjGraphon G).symm a b), adjGraphon_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hprod_ind : ∀ x : U → V,
        (∏ u : U, (S : Set V).indicator (1 : V → ℝ) (x u)) = if ∀ u, x u ∈ S then 1 else 0 := by
      intro x
      split_ifs with hx
      · exact Finset.prod_eq_one fun u _ ↦ by simp [hx u]
      · push Not at hx
        rcases hx with ⟨u, hu⟩
        exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
    simp_rw [hedge, hprod_ind]
    have hcount_hom : (hereditaryCountWith .homomorphism G H S : ℝ) =
        ((Finset.univ : Finset (H →g G)).filter fun φ : H →g G ↦ ∀ u, φ u ∈ S).card := by
      rw [hereditaryCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      congr 1
      refine Fintype.card_congr
        { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2.2⟩⟩
          invFun := fun φ ↦ ⟨φ.1, fun h ↦ absurd h (by decide), (Finset.mem_filter.mp φ.2).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hcount_hom, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    have hite : ∑ x : U → V,
        (if ∀ u v, H.Adj u v → G.Adj (x u) (x v) then (1 : ℝ) else 0) *
          (if ∀ u, x u ∈ S then (1 : ℝ) else 0) =
        ∑ x ∈ (Finset.univ : Finset (U → V)).filter
          (fun x ↦ ∀ u v, H.Adj u v → G.Adj (x u) (x v)),
          if ∀ u, x u ∈ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hite, ← Finset.sum_coe_sort ((Finset.univ : Finset (U → V)).filter
      (fun x ↦ ∀ u v, H.Adj u v → G.Adj (x u) (x v)))]
    let eHomSort : (H →g G) ≃ ↥((Finset.univ : Finset (U → V)).filter
        (fun x ↦ ∀ u v, H.Adj u v → G.Adj (x u) (x v))) :=
      { toFun := fun φ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ φ.map_adj h⟩⟩
        invFun := fun x ↦ ⟨x.1, fun h ↦ (Finset.mem_filter.mp x.2).2 _ _ h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Fintype.sum_equiv eHomSort _ _ fun _ ↦ rfl).symm
  have hmode_diff :
      |(hereditaryCountWith mode G H S : ℝ) - (hereditaryCountWith .homomorphism G H S : ℝ)| ≤
        (Nat.choose r 2 : ℝ) * (n : ℝ) ^ (r - 1) := by
    cases mode
    · have hle :
          hereditaryCountWith .injective G H S ≤ hereditaryCountWith .homomorphism G H S := by
        rw [hereditaryCountWith_def, hereditaryCountWith_def]
        exact Nat.card_le_card_of_injective
          (fun φ : {φ : H →g G // (CountingMode.injective = .injective →
              Function.Injective φ) ∧ ∀ u, φ u ∈ S} ↦
            (⟨φ.1, fun h ↦ absurd h (by decide), φ.2.2⟩ :
              {φ : H →g G // (CountingMode.homomorphism = .injective →
                Function.Injective φ) ∧ ∀ u, φ u ∈ S}))
          fun x₁ x₂ h ↦ Subtype.ext (Subtype.mk.inj h)
      have hdiff_nat :
          hereditaryCountWith .homomorphism G H S - hereditaryCountWith .injective G H S ≤
            Nat.card {x : U → V // ¬ Function.Injective x} := by
        let Fhom := (Finset.univ : Finset (H →g G)).filter fun φ : H →g G ↦ ∀ u, φ u ∈ S
        let Finj := Fhom.filter fun φ : H →g G ↦ Function.Injective φ
        have hch : hereditaryCountWith .homomorphism G H S = Fhom.card := by
          rw [hereditaryCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2.2⟩⟩
              invFun := fun φ ↦ ⟨φ.1, fun h ↦ absurd h (by decide), (Finset.mem_filter.mp φ.2).2⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hci : hereditaryCountWith .injective G H S = Finj.card := by
          rw [hereditaryCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2.2⟩, φ.2.1 rfl⟩⟩
              invFun := fun φ ↦ ⟨φ.1, fun _ ↦ (Finset.mem_filter.mp φ.2).2,
                (Finset.mem_filter.mp (Finset.mem_filter.mp φ.2).1).2⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hnoninj : (Fhom \ Finj).card ≤
            (Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card :=
          Finset.card_le_card_of_injOn (fun φ : H →g G ↦ (φ : U → V))
            (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun hinj ↦ (Finset.mem_sdiff.mp hφ).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hφ).1, hinj⟩)⟩)
            fun _ _ _ _ h ↦ DFunLike.coe_injective h
        have hcard_nat : Nat.card {x : U → V // ¬ Function.Injective x} =
            (Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hsub_inj : Finj ⊆ Fhom := Finset.filter_subset _ Fhom
        rw [hch, hci, ← Finset.card_sdiff_add_card_eq_card hsub_inj,
          Nat.add_sub_cancel, hcard_nat]
        exact hnoninj
      have hcast :
          |(hereditaryCountWith .injective G H S : ℝ) -
              (hereditaryCountWith .homomorphism G H S : ℝ)| =
            ((hereditaryCountWith .homomorphism G H S -
              hereditaryCountWith .injective G H S : ℕ) : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle]
      rw [hcast]
      exact le_trans (by exact_mod_cast hdiff_nat) card_noninjective_fun_le
    · simp only [sub_self, abs_zero]
      positivity
  have hnoninj_div :
      |(hereditaryCountWith mode G H S : ℝ) / (n : ℝ) ^ r -
          weightedHomDensityConst μ H (adjGraphon G) ((S : Set V).indicator 1)| ≤
        (Nat.choose r 2 : ℝ) / (n : ℝ) := by
    have hdiv : (hereditaryCountWith mode G H S : ℝ) / (n : ℝ) ^ r -
          weightedHomDensityConst μ H (adjGraphon G) ((S : Set V).indicator 1) =
        ((hereditaryCountWith mode G H S : ℝ) -
          (hereditaryCountWith .homomorphism G H S : ℝ)) / (n : ℝ) ^ r := by
      rw [← h_t_hom]
      field_simp [hnr_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hnr_pos, div_le_div_iff₀ hnr_pos hn_pos]
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hc0 : Nat.choose r 2 = 0 := by simp [hr0]
      rw [hc0, Nat.cast_zero, zero_mul]
      have h0 : |(hereditaryCountWith mode G H S : ℝ) -
          (hereditaryCountWith .homomorphism G H S : ℝ)| = 0 := by
        have hle0 := hmode_diff
        simp only [hc0, Nat.cast_zero, zero_mul] at hle0
        exact le_antisymm hle0 (abs_nonneg _)
      simp [h0]
    · have hpow_eq : (n : ℝ) ^ (r - 1) * (n : ℝ) = (n : ℝ) ^ r := by
        conv_rhs => rw [← Nat.sub_add_cancel hrpos, pow_succ]
      calc |(hereditaryCountWith mode G H S : ℝ) -
              (hereditaryCountWith .homomorphism G H S : ℝ)| * (n : ℝ)
          ≤ ((Nat.choose r 2 : ℝ) * (n : ℝ) ^ (r - 1)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hmode_diff hn_pos.le
        _ = (Nat.choose r 2 : ℝ) * (n : ℝ) ^ r := by rw [mul_assoc, hpow_eq]
  have hcount : |weightedHomDensityConst μ H (adjGraphon G) ((S : Set V).indicator 1) -
        weightedHomDensityConst μ H K ((S : Set V).indicator 1)| ≤
      4 * (H.edgeFinset.card : ℝ) * cutNorm μ ((adjGraphon G).toSymmKernel - K.toSymmKernel) :=
    lemma_counting H (adjGraphon G) K (fun _ ↦ (S : Set V).indicator 1)
      (fun _ ↦ Measurable.of_discrete) fun _ x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  have htri := abs_sub_le
    ((hereditaryCountWith mode G H S : ℝ) / (n : ℝ) ^ r)
    (weightedHomDensityConst μ H (adjGraphon G) ((S : Set V).indicator 1))
    (weightedHomDensityConst μ H K ((S : Set V).indicator 1))
  linarith

/-- Exact weighted homomorphism density of a constant graphon on a vertex subset indicator. -/
theorem weightedHomDensityConst_const_indicator
    {U V : Type*} [Fintype U] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] (H : SimpleGraph U) [DecidableRel H.Adj]
    (q : Set.Icc (0 : ℝ) 1) (S : Finset V) :
    weightedHomDensityConst (uniformOn Set.univ) H (Graphon.const (uniformOn Set.univ) q)
        ((S : Set V).indicator 1) =
      (q : ℝ) ^ H.edgeFinset.card * ((S.card : ℝ) / (Fintype.card V : ℝ)) ^ Fintype.card U := by
  classical
  let μ : Measure V := uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let n : ℕ := Fintype.card V
  have hμ_sing : ∀ x : V, μ.real {x} = (n : ℝ)⁻¹ := fun x ↦ by
    simp [μ, Measure.real, uniformOn_univ, n]
  rw [weightedHomDensityConst_def, weightedHomDensity_def]
  have hedge : ∀ x : U → V,
      (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑(Graphon.const μ q) x e) =
        (q : ℝ) ^ H.edgeFinset.card := fun x ↦ by
    have hfac : ∀ e ∈ H.edgeFinset,
        kernelEdgeFactor ⇑(Graphon.const μ q) x e = (q : ℝ) := fun e _ ↦ by
      rcases e with ⟨a, b⟩
      rw [kernelEdgeFactor_mk_of_symm (fun u v ↦ (Graphon.const μ q).symm u v),
        Graphon.const_apply]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const]
  change (∫ x : U → V, (∏ e ∈ H.edgeFinset, kernelEdgeFactor ⇑(Graphon.const μ q) x e) *
      (∏ u : U, (S : Set V).indicator (1 : V → ℝ) (x u)) ∂(Measure.pi fun _ : U ↦ μ)) =
    (q : ℝ) ^ H.edgeFinset.card * ((S.card : ℝ) / (n : ℝ)) ^ Fintype.card U
  simp_rw [hedge]
  rw [integral_const_mul, integral_fintype Integrable.of_finite]
  have hpi : ∀ x : U → V, (Measure.pi fun _ : U ↦ μ).real {x} = ∏ u : U, μ.real {x u} := fun x ↦ by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  simp_rw [smul_eq_mul, hpi, ← Finset.prod_mul_distrib]
  have hprod := Finset.prod_univ_sum (fun _ : U ↦ (Finset.univ : Finset V))
    (fun (_u : U) (v : V) ↦ μ.real {v} * (S : Set V).indicator (1 : V → ℝ) v)
  change (∏ _u : U, ∑ v : V, μ.real {v} * (S : Set V).indicator (1 : V → ℝ) v) =
    ∑ x ∈ Fintype.piFinset (fun _ : U ↦ (Finset.univ : Finset V)),
      ∏ u : U, μ.real {x u} * (S : Set V).indicator (1 : V → ℝ) (x u) at hprod
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  have hrow : (∑ v : V, μ.real {v} * (S : Set V).indicator (1 : V → ℝ) v) =
      (S.card : ℝ) / (n : ℝ) := by
    simp_rw [hμ_sing, ← Finset.mul_sum]
    have hind_sum : (∑ v : V, (S : Set V).indicator (1 : V → ℝ) v) = (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ v ∈ S)]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ S),
          (S : Set V).indicator (1 : V → ℝ) v = (S.card : ℝ) := by
        have hS : Finset.univ.filter (fun v : V ↦ v ∈ S) = S := by ext; simp
        rw [hS]
        have hS1 : ∑ v ∈ S, (S : Set V).indicator (1 : V → ℝ) v = ∑ _v ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hv) _
        simp [hS1]
      have h2 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ S),
          (S : Set V).indicator (1 : V → ℝ) v = 0 :=
        Finset.sum_eq_zero fun v hv ↦
          Set.indicator_of_notMem (Finset.mem_coe.not.mpr (Finset.mem_filter.mp hv).2) _
      rw [h1, h2, add_zero]
    rw [hind_sum, inv_mul_eq_div]
  simp_rw [hrow, Finset.prod_const, Finset.card_univ]

end HereditaryCountBridge

section SharpnessProposition

/-- Elementary telescoping power difference bounds: for `0 ≤ b ≤ a` and `1 ≤ m`,
`m * b ^ (m - 1) * (a - b) ≤ a ^ m - b ^ m ≤ m * a ^ (m - 1) * (a - b)`. -/
theorem pow_sub_pow_bounds {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * b ^ (m - 1) * (a - b) ≤ a ^ m - b ^ m ∧
      a ^ m - b ^ m ≤ (m : ℝ) * a ^ (m - 1) * (a - b) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have ha0 : 0 ≤ a := hb0.trans hba
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hk_le : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb0 hba k
    have hpow_b : b * b ^ (k - 1) = b ^ k := by rw [← pow_succ', hk_sub]
    have hpow_a : a * a ^ (k - 1) = a ^ k := by rw [← pow_succ', hk_sub]
    have hdiff0 : 0 ≤ a - b := sub_nonneg.mpr hba
    constructor
    · calc ((k + 1 : ℕ) : ℝ) * b ^ (k + 1 - 1) * (a - b)
          = b * ((k : ℝ) * b ^ (k - 1) * (a - b)) + (a - b) * b ^ k := by
            rw [Nat.add_sub_cancel]
            push_cast
            rw [← hpow_b]
            ring
        _ ≤ a * ((k : ℝ) * b ^ (k - 1) * (a - b)) + (a - b) * b ^ k := by
            have hnn : 0 ≤ (k : ℝ) * b ^ (k - 1) * (a - b) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 _)) hdiff0
            exact add_le_add_left (mul_le_mul_of_nonneg_right hba hnn) _
        _ ≤ a * (a ^ k - b ^ k) + (a - b) * b ^ k :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih.1 ha0) _
        _ = a ^ (k + 1) - b ^ (k + 1) := hsplit.symm
    · calc a ^ (k + 1) - b ^ (k + 1)
          = a * (a ^ k - b ^ k) + (a - b) * b ^ k := hsplit
        _ ≤ a * ((k : ℝ) * a ^ (k - 1) * (a - b)) + (a - b) * a ^ k :=
            add_le_add (mul_le_mul_of_nonneg_left ih.2 ha0)
              (mul_le_mul_of_nonneg_left hk_le hdiff0)
        _ = ((k + 1 : ℕ) : ℝ) * a ^ (k + 1 - 1) * (a - b) := by
            rw [Nat.add_sub_cancel]
            push_cast
            rw [← hpow_a]
            ring

private noncomputable def adjConstCutNorm (k : ℕ) (hk : 0 < k) (G : SimpleGraph (Fin k))
    (dec : DecidableRel G.Adj) (q : Set.Icc (0 : ℝ) 1) : ℝ :=
  let _inst : DecidableRel G.Adj := dec
  let _instNE : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μ : Measure (Fin k) := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  cutNorm μ ((adjGraphon G).toSymmKernel - (Graphon.const μ q).toSymmKernel)

private lemma adjConstCutNorm_nonneg (k : ℕ) (hk : 0 < k) (G : SimpleGraph (Fin k))
    (dec : DecidableRel G.Adj) (q : Set.Icc (0 : ℝ) 1) :
    0 ≤ adjConstCutNorm k hk G dec q := by
  let _inst : DecidableRel G.Adj := dec
  let _instNE : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let μ : Measure (Fin k) := uniformOn Set.univ
  let _prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact cutNorm_nonneg μ _

/-- Sharpness of linear hereditary quasirandomness: for any graph `H` with `m ≥ 1` edges and
`p ∈ (0, 1)`, there exist graphs `G_j` of strictly increasing orders `n_j` and tolerances
`δ_j → 0` satisfying `HereditaryCountPropWith` (for both injective and homomorphism counts),
`n_j⁻¹ = o(δ_j)`, and `disc_p(G_j) / δ_j → (m p^(m-1))⁻¹`. -/
theorem proposition_sharpness {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (n : ℕ → ℕ) (G : ∀ j, SimpleGraph (Fin (n j))) (δ : ℕ → ℝ),
      StrictMono n ∧ (∀ j, 0 < n j) ∧ (∀ j, 0 < δ j) ∧
        Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        (∀ mode : CountingMode, ∀ j, HereditaryCountPropWith mode H p (δ j) (G j)) ∧
        Filter.Tendsto (fun j ↦ (((n j : ℕ) : ℝ)⁻¹) / δ j) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun j ↦ edgeDiscrepancy (G j) p / δ j) Filter.atTop
          (nhds (((H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1))⁻¹)) := by
  classical
  let r : ℕ := Fintype.card U
  let m : ℕ := H.edgeFinset.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hH
  let t : ℕ → ℝ := fun j ↦ (1 - p) / (j + 2 : ℝ)
  have ht_pos : ∀ j, 0 < t j := fun j ↦ div_pos (sub_pos.mpr hp.2) (by positivity)
  have ht_lt : ∀ j, t j < 1 - p := fun j ↦ by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (j + 2 : ℝ))]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    nlinarith
  let q : ℕ → ℝ := fun j ↦ p + t j
  have hq_mem : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨by linarith [hp.1, ht_pos j], by linarith [ht_lt j]⟩
  let stepCond : ℕ → ℕ → Prop := fun j k ↦
    ∃ hk_pos : 0 < k, (k : ℝ)⁻¹ ≤ t j ^ 2 ∧
      ∃ (G : SimpleGraph (Fin k)) (dec : DecidableRel G.Adj),
        adjConstCutNorm k hk_pos G dec ⟨q j, hq_mem j⟩ ≤ t j ^ 2
  have hex_step : ∀ j N₀, ∃ k > N₀, stepCond j k := by
    intro j N₀
    have ht2_pos : 0 < t j ^ 2 := sq_pos_of_pos (ht_pos j)
    obtain ⟨k, hk_N0, hk_pos, _, hk_inv, hk_diag, hk_prob⟩ :=
      hoeffding_threshold_nat ht2_pos 1 N₀ Nat.one_pos (t j ^ 2)⁻¹
    let _instNE : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    have hprob_μ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    have hk_diag' : 2 / t j ^ 2 ≤ (Fintype.card (Fin k) : ℝ) := by
      simpa [Fintype.card_fin] using hk_diag
    have hk_prob' :
        2 * (4 : ℝ) ^ Fintype.card (Fin k) *
          Real.exp (-(t j ^ 2) ^ 2 * (Fintype.card (Fin k) : ℝ) ^ 2 / 4) < 1 := by
      simpa [Fintype.card_fin] using hk_prob
    obtain ⟨G, dec, hG⟩ := exists_simpleGraph_cutNorm_sub_le (V := Fin k)
      (Graphon.const (uniformOn Set.univ) ⟨q j, hq_mem j⟩) ht2_pos hk_diag' hk_prob'
    have hk_inv_le : (k : ℝ)⁻¹ ≤ t j ^ 2 :=
      (inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hk_pos)).mpr
        ((inv_mul_le_iff₀ ht2_pos).mp (by simpa using hk_inv))
    exact ⟨k, hk_N0, hk_pos, hk_inv_le, G, dec, hG⟩
  have hex_seq : ∃ (n : ℕ → ℕ) (hn_pos : ∀ j, 0 < n j)
      (G : ∀ j, SimpleGraph (Fin (n j))) (decG : ∀ j, DecidableRel (G j).Adj) (ρ : ℕ → ℝ),
      StrictMono n ∧ (∀ j, (Nat.cast (n j) : ℝ)⁻¹ ≤ t j ^ 2) ∧
        (∀ j, ρ j = adjConstCutNorm (n j) (hn_pos j) (G j) (decG j) ⟨q j, hq_mem j⟩) ∧
        (∀ j, 0 ≤ ρ j) ∧ (∀ j, ρ j ≤ t j ^ 2) := by
    let n : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0 0))
      fun j prev ↦ Classical.choose (hex_step (j + 1) prev)
    have hn_cond : ∀ j, stepCond j (n j) := fun j ↦ by
      cases j with
      | zero => exact (Classical.choose_spec (hex_step 0 0)).2
      | succ j => exact (Classical.choose_spec (hex_step (j + 1) (n j))).2
    have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun j ↦
      (Classical.choose_spec (hex_step (j + 1) (n j))).1
    have hn_pos : ∀ j, 0 < n j := fun j ↦ (hn_cond j).1
    let G : ∀ j : ℕ, SimpleGraph (Fin (n j)) := fun j ↦ Classical.choose (hn_cond j).2.2
    let decG : ∀ j : ℕ, DecidableRel (G j).Adj := fun j ↦
      Classical.choose (Classical.choose_spec (hn_cond j).2.2)
    refine ⟨n, hn_pos, G, decG,
      fun j ↦ adjConstCutNorm (n j) (hn_pos j) (G j) (decG j) ⟨q j, hq_mem j⟩,
      hn_strict, fun j ↦ (hn_cond j).2.1, fun _ ↦ rfl,
      fun j ↦ adjConstCutNorm_nonneg (n j) (hn_pos j) (G j) (decG j) ⟨q j, hq_mem j⟩,
      fun j ↦ Classical.choose_spec (Classical.choose_spec (hn_cond j).2.2)⟩
  obtain ⟨n, hn_pos, G, decG, ρ, hn_strict, hn_inv, hρ_def, hρ_nonneg, hρ_le⟩ := hex_seq
  let η : ℕ → ℝ := fun j : ℕ ↦ 4 * (m : ℝ) * ρ j + (Nat.choose r 2 : ℝ) / Nat.cast (n j)
  have hη_nonneg : ∀ j, 0 ≤ η j := fun j ↦ by
    have h1 := hρ_nonneg j
    positivity
  have hη_le : ∀ j, η j ≤ (4 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * t j ^ 2 := fun j ↦ by
    have h1 : 4 * (m : ℝ) * ρ j ≤ 4 * (m : ℝ) * t j ^ 2 :=
      mul_le_mul_of_nonneg_left (hρ_le j) (by positivity)
    have h2 : (Nat.choose r 2 : ℝ) / Nat.cast (n j) ≤ (Nat.choose r 2 : ℝ) * t j ^ 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hn_inv j) (Nat.cast_nonneg _)
    linarith
  let δ : ℕ → ℝ := fun j ↦ (q j ^ m - p ^ m) + η j
  have hpow_bds : ∀ j,
      (m : ℝ) * p ^ (m - 1) * t j ≤ q j ^ m - p ^ m ∧
        q j ^ m - p ^ m ≤ (m : ℝ) * q j ^ (m - 1) * t j := fun j ↦ by
    have hle : p ≤ q j := by linarith [ht_pos j]
    have h := pow_sub_pow_bounds hp.1.le hle hm_pos
    simpa [q, add_sub_cancel_left] using h
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ by
    have h1 : 0 < (m : ℝ) * p ^ (m - 1) * t j := by
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      exact mul_pos (mul_pos hmR (pow_pos hp.1 _)) (ht_pos j)
    linarith [(hpow_bds j).1, hη_nonneg j]
  have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
    simpa [t] using tendsto_const_nhds.div_atTop hnat
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds p) := by
    simpa [q] using tendsto_const_nhds.add ht_tendsto
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hpow_tend : Filter.Tendsto (fun j ↦ q j ^ m - p ^ m) Filter.atTop (nhds 0) := by
      simpa using (hq_tendsto.pow m).sub (tendsto_const_nhds (x := p ^ m))
    have hη_tend : Filter.Tendsto η Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.mul (ht_tendsto.pow 2)) hη_nonneg hη_le
    simpa [δ] using hpow_tend.add hη_tend
  have hP : ∀ mode : CountingMode, ∀ j, HereditaryCountPropWith mode H p (δ j) (G j) := by
    intro mode j
    rw [hereditaryCountPropWith_def]
    intro S
    let _inst : DecidableRel (G j).Adj := decG j
    let _instNE : Nonempty (Fin (n j)) := ⟨⟨0, hn_pos j⟩⟩
    have hnR_pos : (0 : ℝ) < Nat.cast (n j) := Nat.cast_pos.mpr (hn_pos j)
    have hnr_pos : (0 : ℝ) < (Nat.cast (n j) : ℝ) ^ r := pow_pos hnR_pos r
    have hbridge := abs_hereditaryCountWith_div_sub_weightedHomDensity_le (V := Fin (n j))
      mode H (G j) (Graphon.const (uniformOn Set.univ) ⟨q j, hq_mem j⟩) S
    rw [weightedHomDensityConst_const_indicator] at hbridge
    have hcn_eq : cutNorm (uniformOn (Set.univ : Set (Fin (n j))))
        ((adjGraphon (G j)).toSymmKernel -
          (Graphon.const (uniformOn Set.univ) ⟨q j, hq_mem j⟩).toSymmKernel) = ρ j :=
      (hρ_def j).symm
    have hbridge' :
        |(hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
            q j ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r| ≤ η j := by
      rw [hcn_eq] at hbridge
      simpa [Fintype.card_fin, η, m, r] using hbridge
    have hS_le : (S.card : ℝ) / Nat.cast (n j) ≤ 1 := by
      rw [div_le_one hnR_pos]
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ S)
    have hS_pow_le : ((S.card : ℝ) / Nat.cast (n j)) ^ r ≤ 1 :=
      pow_le_one₀ (by positivity) hS_le
    have hlb0 : (0 : ℝ) ≤ (m : ℝ) * p ^ (m - 1) * t j := by
      have hp0 : 0 ≤ p := hp.1.le
      have ht0 : 0 ≤ t j := (ht_pos j).le
      positivity
    have hqp_nonneg : 0 ≤ q j ^ m - p ^ m := by linarith [(hpow_bds j).1, hlb0]
    have hdiff_qp : |q j ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r -
        p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r| ≤ q j ^ m - p ^ m := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hqp_nonneg,
        abs_of_nonneg (pow_nonneg (by positivity) _)]
      exact mul_le_of_le_one_right hqp_nonneg hS_pow_le
    have htri := abs_sub_le
      ((hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r)
      (q j ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r)
      (p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r)
    have hdiv_le : |(hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
        p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r| ≤ δ j := by
      change |(hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
          p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r| ≤ (q j ^ m - p ^ m) + η j
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hnr_pos.le
    have hmul' :
        |((hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
            p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r) * (Nat.cast (n j) : ℝ) ^ r| ≤
          δ j * (Nat.cast (n j) : ℝ) ^ r := by
      rwa [abs_mul, abs_of_pos hnr_pos]
    have heq : ((hereditaryCountWith mode (G j) H S : ℝ) / (Nat.cast (n j) : ℝ) ^ r -
          p ^ m * ((S.card : ℝ) / Nat.cast (n j)) ^ r) * (Nat.cast (n j) : ℝ) ^ r =
        (hereditaryCountWith mode (G j) H S : ℝ) - p ^ m * (S.card : ℝ) ^ r := by
      rw [sub_mul, div_mul_cancel₀ _ hnr_pos.ne', div_pow, mul_assoc,
        div_mul_cancel₀ _ hnr_pos.ne']
    rw [heq] at hmul'
    simpa [Fintype.card_fin, m, r] using hmul'
  have hn_o : Filter.Tendsto (fun j ↦ (Nat.cast (n j) : ℝ)⁻¹ / δ j) Filter.atTop (nhds 0) := by
    have hm_ne : (m : ℝ) * p ^ (m - 1) > 0 := by
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      exact mul_pos hmR (pow_pos hp.1 _)
    have hupper_tend :
        Filter.Tendsto (fun j ↦ ((m : ℝ) * p ^ (m - 1))⁻¹ * t j) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_const_nhds (x := ((m : ℝ) * p ^ (m - 1))⁻¹)).mul ht_tendsto
      rwa [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tend
      (fun j ↦ div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hδ_pos j).le) (fun j ↦ ?_)
    have hδ_lb : (m : ℝ) * p ^ (m - 1) * t j ≤ δ j := by
      dsimp only [δ]
      linarith [(hpow_bds j).1, hη_nonneg j]
    calc (Nat.cast (n j) : ℝ)⁻¹ / δ j
        ≤ t j ^ 2 / δ j := div_le_div_of_nonneg_right (hn_inv j) (hδ_pos j).le
      _ ≤ t j ^ 2 / ((m : ℝ) * p ^ (m - 1) * t j) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hm_ne (ht_pos j)) hδ_lb
      _ = ((m : ℝ) * p ^ (m - 1))⁻¹ * t j := by
          have htne : t j ≠ 0 := (ht_pos j).ne'
          field_simp [htne, hm_ne.ne']
  have hdisc_lim : Filter.Tendsto (fun j ↦ edgeDiscrepancy (G j) p / δ j) Filter.atTop
      (nhds (((m : ℝ) * p ^ (m - 1))⁻¹)) := by
    have hdisc_diff : ∀ j, |edgeDiscrepancy (G j) p - t j| ≤ ρ j := fun j ↦ by
      let _inst : DecidableRel (G j).Adj := decG j
      let _instNE : Nonempty (Fin (n j)) := ⟨⟨0, hn_pos j⟩⟩
      let μ : Measure (Fin (n j)) := uniformOn Set.univ
      have hprob : IsProbabilityMeasure μ :=
        isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
      let Kp : Graphon (Fin (n j)) μ := Graphon.const μ ⟨p, hp.1.le, hp.2.le⟩
      let Kq : Graphon (Fin (n j)) μ := Graphon.const μ ⟨q j, hq_mem j⟩
      have hdisc_eq : edgeDiscrepancy (G j) p =
          cutNorm μ ((adjGraphon (G j)).toSymmKernel - Kp.toSymmKernel) := by
        rw [edgeDiscrepancy_eq_kernelCutNorm]
        have hker : (fun x y : Fin (n j) ↦ adjGraphon (G j) x y - p) =
            ⇑((adjGraphon (G j)).toSymmKernel - Kp.toSymmKernel) := by
          ext x y
          simp [Kp]
        rw [hker, kernelCutNorm_toSymmKernel]
      have ht_eq : cutNorm μ (Kq.toSymmKernel - Kp.toSymmKernel) = t j := by
        rw [cutNorm_eq_abs_of_forall_eq μ (c := t j)
          (fun x y ↦ by simp [Kq, Kp, q]), abs_of_pos (ht_pos j)]
      have h1 := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub μ
        (adjGraphon (G j)).toSymmKernel Kq.toSymmKernel Kp.toSymmKernel
      have h2 := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub μ
        Kq.toSymmKernel (adjGraphon (G j)).toSymmKernel Kp.toSymmKernel
      rw [cutNorm_sub_rev μ Kq.toSymmKernel (adjGraphon (G j)).toSymmKernel] at h2
      have hρ_eq : cutNorm μ ((adjGraphon (G j)).toSymmKernel - Kq.toSymmKernel) = ρ j :=
        (hρ_def j).symm
      rw [hdisc_eq]
      rw [ht_eq, hρ_eq] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnum_tend : Filter.Tendsto (fun j ↦ edgeDiscrepancy (G j) p / t j) Filter.atTop
        (nhds 1) := by
      have hbd : ∀ j, |edgeDiscrepancy (G j) p / t j - 1| ≤ t j := fun j ↦ by
        have htne : t j ≠ 0 := (ht_pos j).ne'
        rw [show edgeDiscrepancy (G j) p / t j - 1 = (edgeDiscrepancy (G j) p - t j) / t j by
          field_simp [htne]]
        rw [abs_div, abs_of_pos (ht_pos j), div_le_iff₀ (ht_pos j)]
        exact (hdisc_diff j).trans (by rw [← sq]; exact hρ_le j)
      have hdiff0 : Filter.Tendsto (fun j ↦ edgeDiscrepancy (G j) p / t j - 1)
          Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using ht_tendsto.neg) ht_tendsto
          (fun j ↦ (abs_le.mp (hbd j)).1) (fun j ↦ (abs_le.mp (hbd j)).2)
      simpa using hdiff0.add_const 1
    have hden_tend : Filter.Tendsto (fun j ↦ δ j / t j) Filter.atTop
        (nhds ((m : ℝ) * p ^ (m - 1))) := by
      have hqp_tend : Filter.Tendsto (fun j ↦ (q j ^ m - p ^ m) / t j) Filter.atTop
          (nhds ((m : ℝ) * p ^ (m - 1))) := by
        have hup : Filter.Tendsto (fun j ↦ (m : ℝ) * q j ^ (m - 1)) Filter.atTop
            (nhds ((m : ℝ) * p ^ (m - 1))) :=
          tendsto_const_nhds.mul (hq_tendsto.pow (m - 1))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun j ↦ (le_div_iff₀ (ht_pos j)).mpr (hpow_bds j).1)
          (fun j ↦ (div_le_iff₀ (ht_pos j)).mpr (hpow_bds j).2)
      have hη_div : Filter.Tendsto (fun j ↦ η j / t j) Filter.atTop (nhds 0) := by
        have hbound : Filter.Tendsto (fun j ↦ (4 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * t j)
            Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul ht_tendsto
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
          (fun j ↦ div_nonneg (hη_nonneg j) (ht_pos j).le) (fun j ↦ ?_)
        calc η j / t j
            ≤ (4 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * t j ^ 2 / t j :=
              div_le_div_of_nonneg_right (hη_le j) (ht_pos j).le
          _ = (4 * (m : ℝ) + (Nat.choose r 2 : ℝ)) * t j := by
              have htne : t j ≠ 0 := (ht_pos j).ne'
              field_simp [htne]
      have hsum : (fun j ↦ δ j / t j) = fun j ↦ (q j ^ m - p ^ m) / t j + η j / t j := by
        ext j
        dsimp only [δ]
        ring
      rw [hsum]
      simpa using hqp_tend.add hη_div
    have hm_ne : (m : ℝ) * p ^ (m - 1) ≠ 0 := by
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      exact (mul_pos hmR (pow_pos hp.1 _)).ne'
    have hquot := hnum_tend.div hden_tend hm_ne
    have heq : (fun j ↦ edgeDiscrepancy (G j) p / δ j) =
        fun j ↦ (edgeDiscrepancy (G j) p / t j) / (δ j / t j) := by
      ext j
      have htne : t j ≠ 0 := (ht_pos j).ne'
      field_simp [htne]
    rw [heq]
    simpa [one_div, Pi.div_def] using hquot
  exact ⟨n, G, δ, hn_strict, hn_pos, hδ_pos, hδ_tendsto, hP, hn_o, hdisc_lim⟩

end SharpnessProposition

end Papers.arxiv_2610_39317

end
