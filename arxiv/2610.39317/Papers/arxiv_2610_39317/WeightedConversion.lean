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

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2610_39317.Defs

/-!
# Weighted Conversion Lemma

Conversion from subset hereditary subgraph counts (`\mathcal{P}^*_{H,p}(\delta)`) to weighted
homomorphism defects (`\mathrm{def}_{H,p}(W_G)`), from Section 4 (`lem:weighted`) of Jun Yue's
*"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».lemma_weighted`: Hereditary subset-to-weight conversion
  `\mathrm{def}_{H,p}(W_G) \le \delta + r(r-1)/n` under both injective and homomorphism counts.

## Source correspondence

Lemma `lem:weighted` in Section 4 of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

private def coinWeight {V : Type*} [Fintype V] (f : V → ℝ) (ω : V → Bool) : ℝ :=
  ∏ x : V, if ω x then f x else 1 - f x

private lemma coinWeight_nonneg {V : Type*} [Fintype V] {f : V → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (ω : V → Bool) :
    0 ≤ coinWeight f ω := by
  refine Finset.prod_nonneg fun x _ ↦ ?_
  split_ifs
  · exact (hf x).1
  · linarith [(hf x).2]

private lemma sum_coinWeight_eq_one {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ) :
    ∑ ω : V → Bool, coinWeight f ω = 1 := by
  have h : ∏ x : V, ∑ b : Bool, (if b then f x else 1 - f x) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by simp
  rw [Finset.prod_univ_sum (fun _ : V ↦ (Finset.univ : Finset Bool))
    (fun x b ↦ if b then f x else 1 - f x)] at h
  change (∑ ω ∈ Fintype.piFinset (fun _ : V ↦ (Finset.univ : Finset Bool)), coinWeight f ω) = 1 at h
  rwa [Fintype.piFinset_univ] at h

private lemma sum_coinWeight_prod_ind {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℝ) (T : Finset V) :
    ∑ ω : V → Bool, coinWeight f ω * (∏ y ∈ T, if ω y then (1 : ℝ) else 0) =
      ∏ y ∈ T, f y := by
  have hsub : ∀ ω : V → Bool,
      coinWeight f ω * (∏ y ∈ T, if ω y then (1 : ℝ) else 0) =
        ∏ x : V,
          (if x ∈ T then (if ω x then f x else 0) else (if ω x then f x else 1 - f x)) := by
    intro ω
    have hT : (∏ y ∈ T, if ω y then (1 : ℝ) else 0) =
        ∏ x : V, if x ∈ T then (if ω x then (1 : ℝ) else 0) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext x; simp) fun x _ ↦ rfl
    rw [coinWeight, hT, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ T <;> cases ω x <;> simp [hx]
  simp_rw [hsub]
  have hsum := Finset.prod_univ_sum (fun _ : V ↦ (Finset.univ : Finset Bool))
    (fun x b ↦ if x ∈ T then (if b then f x else 0) else (if b then f x else 1 - f x))
  change (∏ x : V, ∑ b : Bool,
    if x ∈ T then (if b then f x else 0) else (if b then f x else 1 - f x)) =
      ∑ ω ∈ Fintype.piFinset (fun _ : V ↦ (Finset.univ : Finset Bool)),
        ∏ x : V, if x ∈ T then (if ω x then f x else 0) else (if ω x then f x else 1 - f x) at hsum
  rw [Fintype.piFinset_univ] at hsum
  rw [← hsum]
  have hfac : ∀ x : V,
      (∑ b : Bool, if x ∈ T then (if b then f x else 0) else (if b then f x else 1 - f x)) =
        if x ∈ T then f x else 1 := by
    intro x
    by_cases hx : x ∈ T
    · simp [hx]
    · simp [hx]
  simp_rw [hfac]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr (by ext x; simp) fun x _ ↦ rfl

/-- Conversion from hereditary subset counts `HereditaryCountPropWith` to weighted homomorphism
defects `hereditaryDefect`. -/
theorem lemma_weighted {U V : Type*} [Fintype U] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V]
    (mode : CountingMode) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p δ : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hP : HereditaryCountPropWith mode H p δ G) :
    hereditaryDefect (uniformOn Set.univ) H (adjGraphon G) p ≤
      δ + (Fintype.card U * (Fintype.card U - 1) : ℕ) / (Fintype.card V : ℝ) := by
  classical
  set μ : Measure V := uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set r : ℕ := Fintype.card U
  set n : ℕ := Fintype.card V
  set m : ℕ := H.edgeFinset.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set D : ℝ := ((r.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (r - 1)
  have htwoD : 2 * D / (n : ℝ) ^ r = ((r * (r - 1) : ℕ) : ℝ) / (n : ℝ) := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · simp [D, hr0]
    · have hr1 : 1 ≤ r := hrpos
      have hchoose : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel']
        exact Nat.even_mul_pred_self r |>.two_dvd
      have hpow_r : (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
      calc 2 * (((r.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (r - 1)) / (n : ℝ) ^ r
          = ((2 * r.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (r - 1) / ((n : ℝ) ^ (r - 1) * n) := by
              rw [← hpow_r]; push_cast; ring
        _ = ((r * (r - 1) : ℕ) : ℝ) / (n : ℝ) := by
              rw [hchoose]
              field_simp [hn_ne]
  have hbdd : ∀ f : V → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      |weightedHomDensityConst μ H (adjGraphon G) f -
          p ^ m * (∫ x, f x ∂μ) ^ r| ≤
        δ + ((r * (r - 1) : ℕ) : ℝ) / (n : ℝ) := by
    intro f hf
    set Sω : (V → Bool) → Finset V := fun ω ↦ Finset.univ.filter fun x ↦ ω x = true
    have hμ_sing : ∀ x : V, μ.real {x} = (n : ℝ)⁻¹ := by
      intro x
      simp [μ, Measure.real, uniformOn_univ, n]
    have h_int_f : ∫ x, f x ∂μ = (n : ℝ)⁻¹ * ∑ x : V, f x := by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [hμ_sing, smul_eq_mul, ← Finset.mul_sum]
    have h_pi_univ : ∀ (g : (U → V) → ℝ),
        ∫ x : U → V, g x ∂(Measure.pi fun _ : U ↦ μ) =
          ((n : ℝ) ^ r)⁻¹ * ∑ x : U → V, g x := by
      intro g
      rw [integral_fintype Integrable.of_finite]
      have hmeasure_pi : ∀ x : U → V, (Measure.pi fun _ : U ↦ μ).real {x} =
          ((n : ℝ) ^ r)⁻¹ := by
        intro x
        rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
        simp_rw [← Measure.real_def, hμ_sing, Finset.prod_const, Finset.card_univ, inv_pow, r]
      simp_rw [hmeasure_pi, smul_eq_mul, ← Finset.mul_sum]
    have h_t_expand : (n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f =
        ∑ φ : H →g G, ∏ u : U, f (φ u) := by
      rw [weightedHomDensityConst_def, weightedHomDensity_def, h_pi_univ,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hn_ne), one_mul]
      have hedge : ∀ x : U → V,
          (∏ e ∈ H.edgeFinset, kernelEdgeFactor (adjGraphon G) x e) =
            if (∀ u v, H.Adj u v → G.Adj (x u) (x v)) then 1 else 0 := by
        intro x
        split_ifs with hhom
        · refine Finset.prod_eq_one fun e he ↦ ?_
          rcases e with ⟨u, v⟩
          rw [SimpleGraph.mem_edgeFinset] at he
          rw [kernelEdgeFactor_mk_of_symm (fun a b ↦ (adjGraphon G).symm a b),
            adjGraphon_apply]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (hhom u v he) h
        · push Not at hhom
          rcases hhom with ⟨u, v, huv, hnot⟩
          have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
          refine Finset.prod_eq_zero hmem ?_
          rw [kernelEdgeFactor_mk_of_symm (fun a b ↦ (adjGraphon G).symm a b),
            adjGraphon_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      simp_rw [hedge]
      have hite : ∑ x : U → V,
          (if ∀ u v, H.Adj u v → G.Adj (x u) (x v) then (1 : ℝ) else 0) * ∏ u : U, f (x u) =
          ∑ x ∈ (Finset.univ : Finset (U → V)).filter
            (fun x ↦ ∀ u v, H.Adj u v → G.Adj (x u) (x v)), ∏ u : U, f (x u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp
      rw [hite]
      rw [← Finset.sum_coe_sort ((Finset.univ : Finset (U → V)).filter
        (fun x ↦ ∀ u v, H.Adj u v → G.Adj (x u) (x v)))]
      let eHomSort : (H →g G) ≃ ↥((Finset.univ : Finset (U → V)).filter
          (fun x ↦ ∀ u v, H.Adj u v → G.Adj (x u) (x v))) :=
        { toFun := fun φ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ φ.map_adj h⟩⟩
          invFun := fun x ↦ ⟨x.1, fun h ↦ (Finset.mem_filter.mp x.2).2 _ _ h⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact (Fintype.sum_equiv eHomSort _ _ fun _ ↦ rfl).symm
    have h_noninj_hom :
        ((Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card : ℝ) ≤ D := by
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
      calc ((Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card : ℝ)
          ≤ (((Finset.univ.filter fun P : Finset U ↦ P.card = 2).biUnion
              fun P ↦ Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card :
                ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ P ∈ Finset.univ.filter (fun P : Finset U ↦ P.card = 2),
              ((Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ Finset.univ.filter (fun P : Finset U ↦ P.card = 2),
              (n : ℝ) ^ (r - 1) := by
              refine Finset.sum_le_sum fun P hP ↦ ?_
              have hP2 : P.card = 2 := (Finset.mem_filter.mp hP).2
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
              have heq_card :
                  (Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card ≤
                    n ^ (r - 1) := by
                have hmap :
                    (Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card ≤
                      Fintype.card ({u : U // u ∉ P} ⊕ Unit → V) := by
                  rw [← Fintype.card_coe]
                  refine Fintype.card_le_of_injective
                    (fun x s ↦ match s with
                      | Sum.inl u => x.1 u.1
                      | Sum.inr () => x.1 u₀) fun x₁ x₂ h ↦ ?_
                  apply Subtype.ext
                  ext u
                  by_cases hu : u ∈ P
                  · have h1 := congr_fun h (Sum.inr ())
                    exact ((Finset.mem_filter.mp x₁.2).2 u hu u₀ hu₀).trans
                      (h1.trans ((Finset.mem_filter.mp x₂.2).2 u hu u₀ hu₀).symm)
                  · exact congr_fun h (Sum.inl ⟨u, hu⟩)
                calc (Finset.univ.filter fun x : U → V ↦ ∀ u ∈ P, ∀ v ∈ P, x u = x v).card
                    ≤ n ^ (Fintype.card ({u : U // u ∉ P} ⊕ Unit)) := by
                      rw [Fintype.card_fun] at hmap
                      simpa [n] using hmap
                  _ ≤ n ^ (r - 1) := by
                      apply Nat.pow_le_pow_right Fintype.card_pos
                      have hsplit : Fintype.card {u : U // u ∉ P} + P.card = r := by
                        have hsub_compl := Finset.card_sdiff_add_card_eq_card
                          (Finset.subset_univ P)
                        have hcompl : Fintype.card {u : U // u ∉ P} =
                            (Finset.univ \ P).card := by
                          rw [← Fintype.card_coe]
                          refine Fintype.card_congr
                            { toFun := fun u ↦ ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩
                              invFun := fun u ↦ ⟨u.1, (Finset.mem_sdiff.mp u.2).2⟩
                              left_inv := fun ⟨_, _⟩ ↦ rfl
                              right_inv := fun ⟨_, _⟩ ↦ rfl }
                        rw [hcompl, hsub_compl, Finset.card_univ]
                      rw [Fintype.card_sum, Fintype.card_unit]
                      omega
              exact_mod_cast heq_card
        _ = D := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp only [r, D]
              congr 1
              have hcard_eq : (Finset.univ.filter fun P : Finset U ↦ P.card = 2) =
                  Finset.univ.powersetCard 2 := by
                ext P; simp
              rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ]
    have h_EN : ∑ ω : V → Bool, coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ) =
        ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
            (fun φ : H →g G ↦ mode = .injective → Function.Injective φ),
          ∏ y ∈ (Finset.univ : Finset U).image φ, f y := by
      have hcount : ∀ ω : V → Bool,
          (hereditaryCountWith mode G H (Sω ω) : ℝ) =
            ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun φ : H →g G ↦ mode = .injective → Function.Injective φ),
              ∏ y ∈ (Finset.univ : Finset U).image φ, if ω y then (1 : ℝ) else 0 := by
        intro ω
        rw [hereditaryCountWith_def, Nat.card_eq_fintype_card]
        have hfin : Fintype.card {φ : H →g G // (mode = .injective → Function.Injective φ) ∧
            ∀ u, φ u ∈ Sω ω} =
            ((Finset.univ : Finset (H →g G)).filter fun φ : H →g G ↦
              (mode = .injective → Function.Injective φ) ∧ ∀ u, φ u ∈ Sω ω).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun φ ↦ ⟨φ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2⟩⟩
              invFun := fun φ ↦ ⟨φ.1, (Finset.mem_filter.mp φ.2).2⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [hfin, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun (φ : H →g G) _ ↦ ?_
        rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        by_cases hmode : mode = .injective → Function.Injective φ
        · by_cases him : ∀ u, φ u ∈ Sω ω
          · have hprod : (∏ y ∈ (Finset.univ : Finset U).image φ,
                if ω y then (1 : ℝ) else 0) = 1 := by
              refine Finset.prod_eq_one fun y hy ↦ ?_
              rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
              have hu := him u
              simp only [Sω, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact ite_eq_left_iff.mpr fun h ↦ absurd hu h
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hmode, him⟩),
              ite_eq_left_of_eq_true _ _ (eq_true hmode), hprod]
          · have hhim := him
            push Not at hhim
            rcases hhim with ⟨u, hu⟩
            have hprod : (∏ y ∈ (Finset.univ : Finset U).image φ,
                if ω y then (1 : ℝ) else 0) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_image_of_mem φ (Finset.mem_univ u)) ?_
              simp only [Sω, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
            rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ him h.2),
              ite_eq_left_of_eq_true _ _ (eq_true hmode), hprod]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hmode h.1),
            ite_eq_right_of_eq_false _ _ (eq_false hmode)]
      simp_rw [hcount, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      exact sum_coinWeight_prod_ind f ((Finset.univ : Finset U).image φ)
    have h_diff_N : |(n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f -
        ∑ ω : V → Bool, coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ)| ≤ D := by
      rw [h_t_expand, h_EN]
      have hterm : ∀ φ : H →g G, Function.Injective φ →
          ∏ u : U, f (φ u) = ∏ y ∈ (Finset.univ : Finset U).image φ, f y := fun φ hφ ↦ by
        rw [Finset.prod_image fun a _ b _ h ↦ hφ h]
      have hsplit1 : ∑ φ : H →g G, ∏ u : U, f (φ u) =
          (∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
              (fun (φ : H →g G) ↦ Function.Injective φ),
            ∏ u : U, f (φ u)) +
            ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ ¬ Function.Injective φ),
              ∏ u : U, f (φ u) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have hsplit2 :
          ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
              (fun (φ : H →g G) ↦ mode = .injective → Function.Injective φ),
            ∏ y ∈ (Finset.univ : Finset U).image φ, f y =
          (∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
              (fun (φ : H →g G) ↦ Function.Injective φ),
            ∏ y ∈ (Finset.univ : Finset U).image φ, f y) +
            ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦
                  (mode = .injective → Function.Injective φ) ∧ ¬ Function.Injective φ),
              ∏ y ∈ (Finset.univ : Finset U).image φ, f y := by
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (H →g G)).filter
            fun (φ : H →g G) ↦ mode = .injective → Function.Injective φ)
          (fun (φ : H →g G) ↦ Function.Injective φ)]
        congr 1
        · refine Finset.sum_congr (by ext φ; simp; tauto) fun _ _ ↦ rfl
        · refine Finset.sum_congr (by ext φ; simp [and_comm]) fun _ _ ↦ rfl
      have hmatch :
          ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
              (fun (φ : H →g G) ↦ Function.Injective φ),
            ∏ u : U, f (φ u) =
          ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
              (fun (φ : H →g G) ↦ Function.Injective φ),
            ∏ y ∈ (Finset.univ : Finset U).image φ, f y :=
        Finset.sum_congr rfl fun φ hφ ↦ hterm φ (Finset.mem_filter.mp hφ).2
      rw [hsplit1, hsplit2, hmatch]
      have hsub :
          ((∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ Function.Injective φ),
              ∏ y ∈ Finset.univ.image φ, f y) +
            ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ ¬ Function.Injective φ),
              ∏ u : U, f (φ u)) -
          ((∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ Function.Injective φ),
              ∏ y ∈ Finset.univ.image φ, f y) +
            ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦
                  (mode = .injective → Function.Injective φ) ∧ ¬ Function.Injective φ),
              ∏ y ∈ Finset.univ.image φ, f y) =
          ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
              (fun (φ : H →g G) ↦ ¬ Function.Injective φ),
            (∏ u : U, f (φ u) -
              if (mode = .injective → Function.Injective φ) then
                ∏ y ∈ Finset.univ.image φ, f y else 0) := by
        rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (H →g G)).filter fun (φ : H →g G) ↦ ¬ Function.Injective φ)
          (fun (φ : H →g G) ↦ mode = .injective → Function.Injective φ)]
        have hzero :
            ∑ φ ∈ ((Finset.univ : Finset (H →g G)).filter
                  fun (φ : H →g G) ↦ ¬ Function.Injective φ).filter
              (fun (φ : H →g G) ↦ ¬ (mode = .injective → Function.Injective φ)),
              (if (mode = .injective → Function.Injective φ) then
                ∏ y ∈ Finset.univ.image φ, f y else (0 : ℝ)) = 0 :=
          Finset.sum_eq_zero fun φ hφ ↦ by simp [(Finset.mem_filter.mp hφ).2]
        rw [hzero, add_zero]
        refine Finset.sum_congr (by ext φ; simp [and_comm]) fun φ hφ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hφ.2 h).symm
      rw [hsub]
      calc |∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ ¬ Function.Injective φ),
              (∏ u : U, f (φ u) -
                if (mode = .injective → Function.Injective φ) then
                  ∏ y ∈ Finset.univ.image φ, f y else 0)|
          ≤ ∑ φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ ¬ Function.Injective φ),
              |∏ u : U, f (φ u) -
                if (mode = .injective → Function.Injective φ) then
                  ∏ y ∈ Finset.univ.image φ, f y else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _φ ∈ (Finset.univ : Finset (H →g G)).filter
                (fun (φ : H →g G) ↦ ¬ Function.Injective φ),
              (1 : ℝ) := by
              refine Finset.sum_le_sum fun φ _ ↦ ?_
              have hp1 : ∏ u : U, f (φ u) ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨Finset.prod_nonneg fun u _ ↦ (hf _).1,
                  Finset.prod_le_one₀ (fun u _ ↦ (hf _).1) fun u _ ↦ (hf _).2⟩
              have hp2 : (if (mode = .injective → Function.Injective φ) then
                  ∏ y ∈ Finset.univ.image φ, f y else 0) ∈ Set.Icc (0 : ℝ) 1 := by
                split_ifs
                · exact ⟨Finset.prod_nonneg fun y _ ↦ (hf _).1,
                    Finset.prod_le_one₀ (fun y _ ↦ (hf _).1) fun y _ ↦ (hf _).2⟩
                · exact ⟨le_rfl, zero_le_one⟩
              rw [abs_le]
              constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
        _ ≤ ((Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_le_card_of_injOn (fun φ : H →g G ↦ (φ : U → V))
                (s := (Finset.univ : Finset (H →g G)).filter
                  (fun φ : H →g G ↦ ¬ Function.Injective φ))
                (t := (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x))
                (fun (φ : H →g G) hφ ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩)
                (fun (φ₁ : H →g G) _ (φ₂ : H →g G) _ h ↦ DFunLike.coe_injective h)
        _ ≤ D := h_noninj_hom
    have h_sr : (∑ x : V, f x) ^ r = ∑ x : U → V, ∏ u : U, f (x u) := by
      have hr_pow : (∑ x : V, f x) ^ r = ∏ _u : U, ∑ x : V, f x := by
        simp [r]
      rw [hr_pow, Finset.prod_univ_sum (fun _ : U ↦ (Finset.univ : Finset V)) (fun _ x ↦ f x),
        Fintype.piFinset_univ]
    have h_ES : ∑ ω : V → Bool, coinWeight f ω * ((Sω ω).card : ℝ) ^ r =
        ∑ x : U → V, ∏ y ∈ (Finset.univ : Finset U).image x, f y := by
      have hcard_pow : ∀ ω : V → Bool,
          ((Sω ω).card : ℝ) ^ r =
            ∑ x : U → V, ∏ y ∈ (Finset.univ : Finset U).image x, if ω y then (1 : ℝ) else 0 := by
        intro ω
        have hsum_ind : ((Sω ω).card : ℝ) = ∑ v : V, if ω v then (1 : ℝ) else 0 := by
          rw [Finset.card_filter]
          simp
        rw [hsum_ind]
        have hr_pow : (∑ v : V, if ω v then (1 : ℝ) else 0) ^ r =
            ∏ _u : U, ∑ v : V, if ω v then (1 : ℝ) else 0 := by
          simp [r]
        rw [hr_pow, Finset.prod_univ_sum (fun _ : U ↦ (Finset.univ : Finset V))
          (fun _ v ↦ if ω v then (1 : ℝ) else 0), Fintype.piFinset_univ]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hall : ∀ u : U, ω (x u) = true
        · have h1 : (∏ u : U, if ω (x u) then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun u _ ↦ by simp [hall u]
          have h2 : (∏ y ∈ Finset.univ.image x, if ω y then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun y hy ↦ by
              rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
              simp [hall u]
          exact h1.trans h2.symm
        · push Not at hall
          rcases hall with ⟨u, hu⟩
          have hu' : ω (x u) = false := Bool.eq_false_iff.mpr hu
          have h1 : (∏ v : U, if ω (x v) then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu'])
          have h2 : (∏ y ∈ Finset.univ.image x, if ω y then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_image_of_mem x (Finset.mem_univ u)) (by simp [hu'])
          exact h1.trans h2.symm
      simp_rw [hcard_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact sum_coinWeight_prod_ind f (Finset.univ.image x)
    have h_diff_S : |((∑ x : V, f x) ^ r) -
        ∑ ω : V → Bool, coinWeight f ω * ((Sω ω).card : ℝ) ^ r| ≤ D := by
      rw [h_sr, h_ES]
      have hterm : ∀ x : U → V, Function.Injective x →
          ∏ u : U, f (x u) = ∏ y ∈ (Finset.univ : Finset U).image x, f y := fun x hx ↦ by
        rw [Finset.prod_image fun a _ b _ h ↦ hx h]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (U → V))
        (fun x ↦ Function.Injective x)]
      have hsplit_r : ∑ x : U → V, ∏ y ∈ (Finset.univ : Finset U).image x, f y =
          (∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ Function.Injective x),
            ∏ y ∈ (Finset.univ : Finset U).image x, f y) +
            ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
              ∏ y ∈ (Finset.univ : Finset U).image x, f y := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit_r]
      have hsub :
          ((∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ Function.Injective x),
              ∏ u : U, f (x u)) +
            ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
              ∏ u : U, f (x u)) -
          ((∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ Function.Injective x),
              ∏ y ∈ Finset.univ.image x, f y) +
            ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
              ∏ y ∈ Finset.univ.image x, f y) =
          ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
            (∏ u : U, f (x u) - ∏ y ∈ Finset.univ.image x, f y) := by
        have hmatch :
            ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ Function.Injective x),
              ∏ u : U, f (x u) =
            ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ Function.Injective x),
              ∏ y ∈ Finset.univ.image x, f y :=
          Finset.sum_congr rfl fun x hx ↦ hterm x (Finset.mem_filter.mp hx).2
        rw [hmatch, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
      rw [hsub]
      calc |∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
              (∏ u : U, f (x u) - ∏ y ∈ Finset.univ.image x, f y)|
          ≤ ∑ x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
              |∏ u : U, f (x u) - ∏ y ∈ Finset.univ.image x, f y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ (Finset.univ : Finset (U → V)).filter (fun x ↦ ¬ Function.Injective x),
              (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hp1 : ∏ u : U, f (x u) ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨Finset.prod_nonneg fun u _ ↦ (hf _).1,
                  Finset.prod_le_one₀ (fun u _ ↦ (hf _).1) fun u _ ↦ (hf _).2⟩
              have hp2 : ∏ y ∈ Finset.univ.image x, f y ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨Finset.prod_nonneg fun y _ ↦ (hf _).1,
                  Finset.prod_le_one₀ (fun y _ ↦ (hf _).1) fun y _ ↦ (hf _).2⟩
              rw [abs_le]
              constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
        _ = ((Finset.univ.filter fun x : U → V ↦ ¬ Function.Injective x).card : ℝ) := by
              simp
        _ ≤ D := h_noninj_hom
    have h_hered :
        |∑ ω : V → Bool, coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ) -
            p ^ m * ∑ ω : V → Bool, coinWeight f ω * ((Sω ω).card : ℝ) ^ r| ≤
          δ * (n : ℝ) ^ r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ ω : V → Bool, (coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ) -
              p ^ m * (coinWeight f ω * ((Sω ω).card : ℝ) ^ r))|
          ≤ ∑ ω : V → Bool, |coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ) -
              p ^ m * (coinWeight f ω * ((Sω ω).card : ℝ) ^ r)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω : V → Bool, coinWeight f ω *
              |(hereditaryCountWith mode G H (Sω ω) : ℝ) - p ^ m * ((Sω ω).card : ℝ) ^ r| := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              have hfac : coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ) -
                  p ^ m * (coinWeight f ω * ((Sω ω).card : ℝ) ^ r) =
                  coinWeight f ω * ((hereditaryCountWith mode G H (Sω ω) : ℝ) -
                    p ^ m * ((Sω ω).card : ℝ) ^ r) := by ring
              rw [hfac, abs_mul, abs_of_nonneg (coinWeight_nonneg hf ω)]
        _ ≤ ∑ ω : V → Bool, coinWeight f ω * (δ * (n : ℝ) ^ r) := by
              refine Finset.sum_le_sum fun ω _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hP (Sω ω)) (coinWeight_nonneg hf ω)
        _ = δ * (n : ℝ) ^ r := by
              rw [← Finset.sum_mul, sum_coinWeight_eq_one, one_mul]
    have h_pm : p ^ m ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
    have h_pm_nonneg : 0 ≤ p ^ m := pow_nonneg hp.1.le _
    have h_main_nr : |(n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f -
        p ^ m * (∑ x : V, f x) ^ r| ≤ δ * (n : ℝ) ^ r + (1 + p ^ m) * D := by
      have htri1 := abs_sub_le
        ((n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f)
        (∑ ω : V → Bool, coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ))
        (p ^ m * (∑ x : V, f x) ^ r)
      have htri2 := abs_sub_le
        (∑ ω : V → Bool, coinWeight f ω * (hereditaryCountWith mode G H (Sω ω) : ℝ))
        (p ^ m * ∑ ω : V → Bool, coinWeight f ω * ((Sω ω).card : ℝ) ^ r)
        (p ^ m * (∑ x : V, f x) ^ r)
      have h3 : |p ^ m * ∑ ω : V → Bool, coinWeight f ω * ((Sω ω).card : ℝ) ^ r -
          p ^ m * (∑ x : V, f x) ^ r| ≤ p ^ m * D := by
        rw [← mul_sub, abs_mul, abs_of_nonneg h_pm_nonneg, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left h_diff_S h_pm_nonneg
      linarith
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
    have hdiv : |weightedHomDensityConst μ H (adjGraphon G) f - p ^ m * (∫ x, f x ∂μ) ^ r| =
        ((n : ℝ) ^ r)⁻¹ *
          |(n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f -
            p ^ m * (∑ x : V, f x) ^ r| := by
      have h_eq : ((n : ℝ) ^ r)⁻¹ *
            ((n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f -
              p ^ m * (∑ x : V, f x) ^ r) =
          weightedHomDensityConst μ H (adjGraphon G) f - p ^ m * (∫ x, f x ∂μ) ^ r := by
        rw [h_int_f, mul_pow, inv_pow]
        field_simp [hn_ne]
      rw [← h_eq, abs_mul, abs_of_pos (inv_pos.mpr hnr_pos)]
    rw [hdiv]
    calc ((n : ℝ) ^ r)⁻¹ *
            |(n : ℝ) ^ r * weightedHomDensityConst μ H (adjGraphon G) f -
              p ^ m * (∑ x : V, f x) ^ r|
        ≤ ((n : ℝ) ^ r)⁻¹ * (δ * (n : ℝ) ^ r + (1 + p ^ m) * D) :=
            mul_le_mul_of_nonneg_left h_main_nr (by positivity)
      _ ≤ ((n : ℝ) ^ r)⁻¹ * (δ * (n : ℝ) ^ r + 2 * D) := by
            gcongr
            linarith
      _ = δ + 2 * D / (n : ℝ) ^ r := by
            field_simp [hnr_pos.ne']
      _ = δ + ((r * (r - 1) : ℕ) : ℝ) / (n : ℝ) := by rw [htwoD]
  rw [hereditaryDefect_def]
  refine csSup_le ?_ ?_
  · refine ⟨_, 0, measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rintro d ⟨f, _, hf, rfl⟩
    exact hbdd f hf

end Papers.arxiv_2610_39317

end
