module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, "Proximity operator
   of the weighted squared $\ell_{2,\infty}$ norm with applications", arXiv:2609.30237,
   https://arxiv.org/abs/2609.30237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30237.Defs

/-!
# Proximity Operator of the Negated Weighted Squared $\ell_{2,\infty}$ Norm

Formalization of Section 2.2 of *Proximity operator of the weighted squared $\ell_{2,\infty}$
norm with applications* (`arXiv:2609.30237`), establishing weak convexity calculus rules and the
closed-form proximal operator of $f(\mathbf{x}) = \max_{1 \le i \le N} (-\omega_i \|x_i\|^2)$
and its translated counterpart.

## Main declarations

- `Papers.arxiv_2609_30237.isWeaklyConvexEReal_piSum`,
  `Papers.arxiv_2609_30237.proximalMap_piSum_of_isWeaklyConvexEReal`,
  `Papers.arxiv_2609_30237.isWeaklyConvex_piSum`,
  `Papers.arxiv_2609_30237.proximalMap_piSum_of_isWeaklyConvex` (Lemma 2.3: separable sums).
- `Papers.arxiv_2609_30237.isWeaklyConvexEReal_comp_sub`,
  `Papers.arxiv_2609_30237.proximalMap_comp_sub_of_isWeaklyConvexEReal`,
  `Papers.arxiv_2609_30237.isWeaklyConvex_comp_sub`,
  `Papers.arxiv_2609_30237.proximalMap_comp_sub_of_isWeaklyConvex` (Lemma 2.4: translations).
- `Papers.arxiv_2609_30237.isWeaklyConvex_negWeightedL2InftySq`,
  `Papers.arxiv_2609_30237.proximalMap_negWeightedL2InftySq_eq` (Proposition 2.5).
- `Papers.arxiv_2609_30237.isMaxOn_weaklyConvexAuxObj_single_of_eq_zero`,
  `Papers.arxiv_2609_30237.weaklyConvexThresholdPred_last`,
  `Papers.arxiv_2609_30237.weaklyConvexThresholdIdx_spec`,
  `Papers.arxiv_2609_30237.weaklyConvexSimplexSol_mem_stdSimplex`,
  `Papers.arxiv_2609_30237.isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol`,
  `Papers.arxiv_2609_30237.eq_weaklyConvexSimplexSol_of_isMaxOn` (Proposition 2.6).
- `Papers.arxiv_2609_30237.proximalMap_negWeightedL2InftySq_closed_form`,
  `Papers.arxiv_2609_30237.proximalMap_negWeightedL2InftySqShift_eq`,
  `Papers.arxiv_2609_30237.proximalMap_negWeightedL2InftySqShift_closed_form` (closed-form
  proximal operators).

## Source correspondence

Corresponds to `main_prox.tex` (`arXiv:2609.30237`) Section 2.2:
- Lemma 2.3: `isWeaklyConvexEReal_piSum`,
  `proximalMap_piSum_of_isWeaklyConvexEReal`, `isWeaklyConvex_piSum`,
  `proximalMap_piSum_of_isWeaklyConvex`.
- Lemma 2.4: `isWeaklyConvexEReal_comp_sub`,
  `proximalMap_comp_sub_of_isWeaklyConvexEReal`, `isWeaklyConvex_comp_sub`,
  `proximalMap_comp_sub_of_isWeaklyConvex`.
- Proposition 2.5:
  `isWeaklyConvex_negWeightedL2InftySq`, `proximalMap_negWeightedL2InftySq_eq`.
- Proposition 2.6:
  `isMaxOn_weaklyConvexAuxObj_single_of_eq_zero`, `weaklyConvexThresholdPred_last`,
  `weaklyConvexThresholdIdx_spec`, `weaklyConvexSimplexSol_mem_stdSimplex`,
  `isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol`, `eq_weaklyConvexSimplexSol_of_isMaxOn`,
  and the closed-form proximal identities.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_30237

/-! ### Lemma 2.3: Separable sum of weakly convex functions -/

section SeparableSum

private lemma piLp_norm_sq_eq {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    (x : PiLp 2 (fun _ : Fin N ↦ H)) : ‖x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ H) x

private lemma convexOn_block_norm_sq {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (i : Fin N) :
    ConvexOn ℝ Set.univ (fun x : PiLp 2 (fun _ : Fin N ↦ H) ↦ ‖x i‖ ^ 2) := by
  have hconv : ConvexOn ℝ Set.univ (fun z : H ↦ ‖z‖ ^ 2) :=
    ConvexOn.pow (convexOn_norm convex_univ) (fun _ _ ↦ norm_nonneg _) 2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa using hconv.2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  cases a <;> cases b <;> simp at ha hb ⊢

private lemma ereal_add_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  cases a <;> cases b <;> simp at ha hb ⊢

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, EReal.coe_add, ih]

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_ereal_ne_top {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊤) : ∑ i ∈ s, g i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_top (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma lowerSemicontinuous_finset_sum_ereal {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → EReal) (hlsc : ∀ i ∈ s, LowerSemicontinuous (g i))
    (hbot : ∀ i ∈ s, ∀ x, g i x ≠ ⊥) : LowerSemicontinuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert a s ha ih =>
    have h1 := hlsc a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hlsc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    refine h1.add' h2 fun x ↦ EReal.continuousAt_add
      (Or.inr (finset_sum_ereal_ne_bot s (fun i ↦ g i x)
        (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) x)))
      (Or.inl (hbot a (Finset.mem_insert_self a s) x))

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const 0 convex_univ
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convex_epigraph_add_nonneg_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hf : Convex ℝ {p : H × ℝ | f p.1 + ((ρ₁ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}) :
    Convex ℝ {p : H × ℝ | f p.1 + ((ρ₂ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  set c : ℝ := (ρ₂ - ρ₁) / 2
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hρ) zero_le_two
  have hconv_norm : ConvexOn ℝ Set.univ (fun x : H ↦ c * ‖x‖ ^ 2) :=
    (ConvexOn.pow (convexOn_norm convex_univ) (fun _ _ ↦ norm_nonneg _) 2).smul hc
  have hshift : ∀ p : H × ℝ,
      f p.1 + ((ρ₂ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2 →
        (p.1, p.2 - c * ‖p.1‖ ^ 2) ∈
          {q : H × ℝ | f q.1 + ((ρ₁ / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤ q.2} := by
    intro p hp
    simp only [mem_ofPred_eq, EReal.coe_sub]
    have hsplit : f p.1 + ((ρ₂ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) =
        f p.1 + ((ρ₁ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) + ((c * ‖p.1‖ ^ 2 : ℝ) : EReal) := by
      rw [add_assoc, ← EReal.coe_add]; congr 2; dsimp [c]; ring
    rw [hsplit] at hp
    exact (EReal.le_sub_iff_add_le (by simp) (by simp)).2 hp
  have hcomb := hf (hshift p₁ hp₁) (hshift p₂ hp₂) ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb
  have hnorm_ineq := hconv_norm.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hnorm_ineq
  have hsplit : f (a • p₁.1 + b • p₂.1) + ((ρ₂ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) =
      f (a • p₁.1 + b • p₂.1) + ((ρ₁ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) +
        ((c * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) := by
    rw [add_assoc, ← EReal.coe_add]; congr 2; dsimp [c]; ring
  rw [hsplit]
  refine (add_le_add hcomb (EReal.coe_le_coe_iff.mpr hnorm_ineq)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private lemma convex_epigraph_piSum {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : Fin N → H → EReal} (hg_bot : ∀ i x, g i x ≠ ⊥)
    (hg_conv : ∀ i, Convex ℝ {q : H × ℝ | g i q.1 ≤ q.2}) :
    Convex ℝ {p : PiLp 2 (fun _ : Fin N ↦ H) × ℝ | (∑ i : Fin N, g i (p.1 i)) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hp₁
  have hsum_top₁ : ∑ i : Fin N, g i (p₁.1 i) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp₁
  have hsum_top₂ : ∑ i : Fin N, g i (p₂.1 i) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hp₂
  have hterm_top₁ : ∀ i : Fin N, g i (p₁.1 i) ≠ ⊤ := by
    intro i htop
    have hsum_top₁' : ∑ j : Fin N, g j (p₁.1 j) ≠ ⊤ := hsum_top₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop] at hsum_top₁'
    exact hsum_top₁' (EReal.top_add_of_ne_bot
      (finset_sum_ereal_ne_bot _ _ fun j _ ↦ hg_bot j (p₁.1 j)))
  have hterm_top₂ : ∀ i : Fin N, g i (p₂.1 i) ≠ ⊤ := by
    intro i htop
    have hsum_top₂' : ∑ j : Fin N, g j (p₂.1 j) ≠ ⊤ := hsum_top₂
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop] at hsum_top₂'
    exact hsum_top₂' (EReal.top_add_of_ne_bot
      (finset_sum_ereal_ne_bot _ _ fun j _ ↦ hg_bot j (p₂.1 j)))
  have hcoe₁ : ∀ i : Fin N, g i (p₁.1 i) = ((g i (p₁.1 i)).toReal : EReal) :=
    fun i ↦ (EReal.coe_toReal (hterm_top₁ i) (hg_bot i (p₁.1 i))).symm
  have hcoe₂ : ∀ i : Fin N, g i (p₂.1 i) = ((g i (p₂.1 i)).toReal : EReal) :=
    fun i ↦ (EReal.coe_toReal (hterm_top₂ i) (hg_bot i (p₂.1 i))).symm
  have hle_i : ∀ i : Fin N,
      g i ((a • p₁.1 + b • p₂.1) i) ≤
        ((a * (g i (p₁.1 i)).toReal + b * (g i (p₂.1 i)).toReal : ℝ) : EReal) := by
    intro i
    have hq₁ : (p₁.1 i, (g i (p₁.1 i)).toReal) ∈ {q : H × ℝ | g i q.1 ≤ q.2} := by
      simp [← hcoe₁ i]
    have hq₂ : (p₂.1 i, (g i (p₂.1 i)).toReal) ∈ {q : H × ℝ | g i q.1 ≤ q.2} := by
      simp [← hcoe₂ i]
    simpa [smul_eq_mul] using hg_conv i hq₁ hq₂ ha hb hab
  calc ∑ i : Fin N, g i ((a • p₁.1 + b • p₂.1) i)
      ≤ ∑ i : Fin N, ((a * (g i (p₁.1 i)).toReal + b * (g i (p₂.1 i)).toReal : ℝ) : EReal) :=
        Finset.sum_le_sum fun i _ ↦ hle_i i
    _ = ((∑ i : Fin N, (a * (g i (p₁.1 i)).toReal + b * (g i (p₂.1 i)).toReal) : ℝ) : EReal) := by
        rw [ereal_coe_sum]
    _ = ((a * (∑ i : Fin N, (g i (p₁.1 i)).toReal) +
          b * (∑ i : Fin N, (g i (p₂.1 i)).toReal) : ℝ) : EReal) := by
        congr 1; simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have hs₁ : ∑ i : Fin N, (g i (p₁.1 i)).toReal ≤ p₁.2 := by
          rw [← EReal.coe_le_coe_iff, ereal_coe_sum]; simpa [← hcoe₁] using hp₁
        have hs₂ : ∑ i : Fin N, (g i (p₂.1 i)).toReal ≤ p₂.2 := by
          rw [← EReal.coe_le_coe_iff, ereal_coe_sum]; simpa [← hcoe₂] using hp₂
        nlinarith

/-- **Lemma 2.3 (Part 1, extended-real)**: If each $f_i \in \Gamma_{\rho_i}(H)$,
then $f(\mathbf{x}) = \sum_{i=1}^N f_i(x_i)$ belongs to $\Gamma_\rho(H^N)$ with
$\rho = \max_{1 \le i \le N} \rho_i$. -/
theorem isWeaklyConvexEReal_piSum {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : Fin N → H → EReal} {ρ : Fin N → ℝ}
    (hf_prop : ∀ i, TauCeti.IsProper (f i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hf_conv : ∀ i, Convex ℝ {p : H × ℝ | f i p.1 + ((ρ i / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}) :
    let ρMax := Finset.univ.sup' Finset.univ_nonempty ρ
    let F : PiLp 2 (fun _ : Fin N ↦ H) → EReal := fun x ↦ ∑ i : Fin N, f i (x i)
    TauCeti.IsProper F ∧ LowerSemicontinuous F ∧
      Convex ℝ {p : PiLp 2 (fun _ : Fin N ↦ H) × ℝ |
        F p.1 + ((ρMax / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  intro ρMax F
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ finset_sum_ereal_ne_bot Finset.univ _ fun i _ ↦ (hf_prop i).ne_bot (x i), ?_⟩
    choose x₀ hx₀ using fun i ↦ (hf_prop i).exists_ne_top
    exact ⟨WithLp.toLp 2 x₀, finset_sum_ereal_ne_top Finset.univ _ fun i _ ↦ hx₀ i⟩
  · exact lowerSemicontinuous_finset_sum_ereal Finset.univ _
      (fun i _ ↦ (hf_lsc i).comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ H) i))
      (fun i _ x ↦ (hf_prop i).ne_bot (x i))
  · have heq : {p : PiLp 2 (fun _ : Fin N ↦ H) × ℝ |
        F p.1 + ((ρMax / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        {p : PiLp 2 (fun _ : Fin N ↦ H) × ℝ |
          (∑ i : Fin N, (f i (p.1 i) + ((ρMax / 2 * ‖p.1 i‖ ^ 2 : ℝ) : EReal))) ≤ p.2} := by
      ext p
      simp only [mem_ofPred_eq, F, piLp_norm_sq_eq, Finset.mul_sum, ereal_coe_sum,
        Finset.sum_add_distrib]
    rw [heq]
    refine convex_epigraph_piSum
      (g := fun i z ↦ f i z + ((ρMax / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
      (fun i z ↦ ereal_add_ne_bot ((hf_prop i).ne_bot z) (EReal.coe_ne_bot _))
      (fun i ↦ convex_epigraph_add_nonneg_norm_sq
        (Finset.le_sup' ρ (Finset.mem_univ i)) (hf_conv i))

/-- **Lemma 2.3 (Part 2, extended-real)**: Under the hypotheses of `isWeaklyConvexEReal_piSum`
with $\lambda < 1/\rho$, the proximal operator of
$f(\mathbf{x}) = \sum_{i=1}^N f_i(x_i)$ splits blockwise as
$\mathrm{prox}_{\lambda f}(\mathbf{x}) = (\mathrm{prox}_{\lambda f_i}(x_i))_{i=1}^N$. -/
theorem proximalMap_piSum_of_isWeaklyConvexEReal {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : Fin N → H → EReal} {ρ : Fin N → ℝ}
    (hf_prop : ∀ i, TauCeti.IsProper (f i)) (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hf_conv : ∀ i, Convex ℝ {p : H × ℝ | f i p.1 + ((ρ i / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2})
    {lam : ℝ≥0} (hlam : 0 < lam)
    (hlamρ : (lam : ℝ) * Finset.univ.sup' Finset.univ_nonempty ρ < 1)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    TauCeti.proximalMap (fun z : PiLp 2 (fun _ : Fin N ↦ H) ↦ ∑ i : Fin N, f i (z i)) lam x =
      WithLp.toLp 2 (fun i : Fin N ↦ TauCeti.proximalMap (f i) lam (x i)) := by
  set ρMax := Finset.univ.sup' Finset.univ_nonempty ρ
  set F : PiLp 2 (fun _ : Fin N ↦ H) → EReal := fun z ↦ ∑ i : Fin N, f i (z i)
  obtain ⟨hF_prop, hF_lsc, hF_conv⟩ := isWeaklyConvexEReal_piSum hf_prop hf_lsc hf_conv
  have hF_gc : TauCeti.GeodesicallyConvex (-ρMax) F := by
    rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hF_prop.ne_bot]
    convert hF_conv using 2
    ext p
    rw [show (-ρMax / 2 * ‖p.1‖ ^ 2 : ℝ) = -(ρMax / 2 * ‖p.1‖ ^ 2) by ring,
      EReal.coe_neg, sub_eq_add_neg, neg_neg]
  have hF_uniq := TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    hF_prop hF_lsc hF_gc hlam (by linarith) x
  have hF_prox := TauCeti.proximalMap_mem_of_nonempty hF_uniq.exists
  have hi_prox : ∀ i : Fin N,
      TauCeti.proximalMap (f i) lam (x i) ∈ TauCeti.moreauYosidaResolvent (f i) lam (x i) := by
    intro i
    have hi_gc : TauCeti.GeodesicallyConvex (-(ρ i)) (f i) := by
      rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub (hf_prop i).ne_bot]
      convert hf_conv i using 2
      ext p
      rw [show (-(ρ i) / 2 * ‖p.1‖ ^ 2 : ℝ) = -(ρ i / 2 * ‖p.1‖ ^ 2) by ring,
        EReal.coe_neg, sub_eq_add_neg, neg_neg]
    have hρi_le : (lam : ℝ) * ρ i ≤ (lam : ℝ) * ρMax :=
      mul_le_mul_of_nonneg_left (Finset.le_sup' ρ (Finset.mem_univ i)) (NNReal.coe_nonneg lam)
    exact TauCeti.proximalMap_mem_of_nonempty
      (TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
        (hf_prop i) (hf_lsc i) hi_gc hlam (by linarith) (x i)).exists
  set y : PiLp 2 (fun _ : Fin N ↦ H) :=
    WithLp.toLp 2 (fun i : Fin N ↦ TauCeti.proximalMap (f i) lam (x i))
  have hy_mem : y ∈ TauCeti.moreauYosidaResolvent F lam x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    have hsum_le : ∑ i : Fin N, (f i (y i) + ((‖x i - y i‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal)) ≤
        ∑ i : Fin N, (f i (z i) + ((‖x i - z i‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmin_i := (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.1 (hi_prox i)) (mem_univ (z i))
      simpa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam, dist_eq_norm, y] using hmin_i
    simpa [F, Finset.sum_add_distrib, ← ereal_coe_sum, ← Finset.sum_div, piLp_norm_sq_eq,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam, dist_eq_norm] using hsum_le
  exact hF_uniq.unique hF_prox hy_mem

/-- **Lemma 2.3 (real-valued weak convexity)**: Separable sum of $\rho_i$-weakly convex
real-valued functions is $\rho$-weakly convex with $\rho = \max_{1 \le i \le N} \rho_i$. -/
theorem isWeaklyConvex_piSum {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : Fin N → H → ℝ} {ρ : Fin N → ℝ}
    (hf_wc : ∀ i, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i)) :
    NonsmoothOptimization.IsWeaklyConvex (Finset.univ.sup' Finset.univ_nonempty ρ)
      (fun x : PiLp 2 (fun _ : Fin N ↦ H) ↦ ∑ i : Fin N, f i (x i)) := by
  set ρMax := Finset.univ.sup' Finset.univ_nonempty ρ
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hfun :
      (fun x : PiLp 2 (fun _ : Fin N ↦ H) ↦ (∑ i : Fin N, f i (x i)) + (ρMax / 2) * ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin N,
        ((f i (x i) + (ρ i / 2) * ‖x i‖ ^ 2) + ((ρMax - ρ i) / 2) * ‖x i‖ ^ 2) := by
    ext x
    rw [piLp_norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  refine convexOn_finset_sum Finset.univ _ fun i _ ↦ ?_
  have h1 : ConvexOn ℝ Set.univ (fun x : PiLp 2 (fun _ : Fin N ↦ H) ↦
      f i (x i) + (ρ i / 2) * ‖x i‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa using (NonsmoothOptimization.isWeaklyConvex_iff.1 (hf_wc i)).2
      (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  have hc : 0 ≤ (ρMax - ρ i) / 2 :=
    div_nonneg (sub_nonneg.mpr (Finset.le_sup' ρ (Finset.mem_univ i))) zero_le_two
  exact h1.add ((convexOn_block_norm_sq i).smul hc)

/-- **Lemma 2.3 (real-valued proximal decomposition)**: For continuous $\rho_i$-weakly convex
functions $f_i : H \to \mathbb{R}$ and $\lambda < 1 / \max_i \rho_i$, the proximal operator of
$\mathbf{x} \mapsto \sum_{i=1}^N f_i(x_i)$ evaluates coordinatewise. -/
theorem proximalMap_piSum_of_isWeaklyConvex {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : Fin N → H → ℝ} {ρ : Fin N → ℝ}
    (hf_cont : ∀ i, Continuous (f i))
    (hf_wc : ∀ i, NonsmoothOptimization.IsWeaklyConvex (ρ i) (f i))
    {lam : ℝ≥0} (hlam : 0 < lam)
    (hlamρ : (lam : ℝ) * Finset.univ.sup' Finset.univ_nonempty ρ < 1)
    (x : PiLp 2 (fun _ : Fin N ↦ H)) :
    TauCeti.proximalMap
        (fun z : PiLp 2 (fun _ : Fin N ↦ H) ↦ ((∑ i : Fin N, f i (z i) : ℝ) : EReal)) lam x =
      WithLp.toLp 2 (fun i : Fin N ↦ TauCeti.proximalMap (fun w ↦ (f i w : EReal)) lam (x i)) := by
  have hcoe : (fun z : PiLp 2 (fun _ : Fin N ↦ H) ↦ ((∑ i : Fin N, f i (z i) : ℝ) : EReal)) =
      fun z ↦ ∑ i : Fin N, (f i (z i) : EReal) := by
    ext z; exact ereal_coe_sum Finset.univ _
  rw [hcoe]
  refine proximalMap_piSum_of_isWeaklyConvexEReal
    (fun i ↦ TauCeti.isProper_coe (f i))
    (fun i ↦ (continuous_coe_real_ereal.comp (hf_cont i)).lowerSemicontinuous)
    (fun i ↦ ?_) hlam hlamρ x
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc := (NonsmoothOptimization.isWeaklyConvex_iff.1 (hf_wc i)).2
    (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hc
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

end SeparableSum

/-! ### Lemma 2.4: Translation of a weakly convex function -/

section Translation

private lemma half_norm_sq_sub_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ρ : ℝ) (b y : H) :
    ρ / 2 * ‖y‖ ^ 2 = ρ / 2 * ‖y - b‖ ^ 2 + (ρ * ⟪y, b⟫ - ρ / 2 * ‖b‖ ^ 2) := by
  have hnorm : ‖y - b‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real y b
  rw [hnorm]; ring

/-- **Lemma 2.4 (Part 1, extended-real)**: If $f \in \Gamma_\rho(H)$ and $b \in H$, then
$g(x) = f(x - b)$ belongs to $\Gamma_\rho(H)$. -/
theorem isWeaklyConvexEReal_comp_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ρ : ℝ} (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2})
    (b : H) :
    TauCeti.IsProper (fun y ↦ f (y - b)) ∧ LowerSemicontinuous (fun y ↦ f (y - b)) ∧
      Convex ℝ {p : H × ℝ | f (p.1 - b) + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.isProper_iff]
    obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
    exact ⟨fun y ↦ hf_prop.ne_bot (y - b), x₀ + b, by simpa using hx₀⟩
  · exact hf_lsc.comp (continuous_id.sub continuous_const)
  · intro p₁ hp₁ p₂ hp₂ a c ha hc hac
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    set aff : H → ℝ := fun y ↦ ρ * ⟪y, b⟫ - ρ / 2 * ‖b‖ ^ 2
    have hshift : ∀ p : H × ℝ,
        f (p.1 - b) + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2 →
          (p.1 - b, p.2 - aff p.1) ∈
            {q : H × ℝ | f q.1 + ((ρ / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤ q.2} := by
      intro p hp
      simp only [mem_ofPred_eq, EReal.coe_sub]
      rw [half_norm_sq_sub_decomp ρ b p.1, EReal.coe_add, ← add_assoc] at hp
      exact (EReal.le_sub_iff_add_le (by simp) (by simp)).2 hp
    have hcomb := hf_conv (hshift p₁ hp₁) (hshift p₂ hp₂) ha hc hac
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hcomb
    have hsub_lin : (a • p₁.1 + c • p₂.1) - b = a • (p₁.1 - b) + c • (p₂.1 - b) := by
      calc (a • p₁.1 + c • p₂.1) - b
          = (a • p₁.1 + c • p₂.1) - (a + c) • b := by rw [hac, one_smul]
        _ = a • (p₁.1 - b) + c • (p₂.1 - b) := by rw [add_smul, smul_sub, smul_sub]; abel
    have haff_lin : aff (a • p₁.1 + c • p₂.1) = a * aff p₁.1 + c * aff p₂.1 := by
      dsimp [aff]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc ρ * (a * ⟪p₁.1, b⟫ + c * ⟪p₂.1, b⟫) - ρ / 2 * ‖b‖ ^ 2
          = ρ * (a * ⟪p₁.1, b⟫ + c * ⟪p₂.1, b⟫) - (a + c) * (ρ / 2 * ‖b‖ ^ 2) := by
            rw [hac, one_mul]
        _ = a * (ρ * ⟪p₁.1, b⟫ - ρ / 2 * ‖b‖ ^ 2) + c * (ρ * ⟪p₂.1, b⟫ - ρ / 2 * ‖b‖ ^ 2) := by
            ring
    rw [half_norm_sq_sub_decomp ρ b (a • p₁.1 + c • p₂.1), EReal.coe_add, ← add_assoc, hsub_lin]
    change f (a • (p₁.1 - b) + c • (p₂.1 - b)) +
        ((ρ / 2 * ‖a • (p₁.1 - b) + c • (p₂.1 - b)‖ ^ 2 : ℝ) : EReal) +
          (aff (a • p₁.1 + c • p₂.1) : EReal) ≤
            ((a * p₁.2 + c * p₂.2 : ℝ) : EReal)
    rw [haff_lin]
    refine (add_le_add_left hcomb _).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **Lemma 2.4 (Part 2, extended-real)**: For $f \in \Gamma_\rho(H)$, $b \in H$, and
$\lambda < 1/\rho$, the proximal operator of $g(x) = f(x - b)$ satisfies
$\mathrm{prox}_{\lambda g}(x) = b + \mathrm{prox}_{\lambda f}(x - b)$. -/
theorem proximalMap_comp_sub_of_isWeaklyConvexEReal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {ρ : ℝ}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2})
    {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : ρ * (lam : ℝ) < 1) (b x : H) :
    TauCeti.proximalMap (fun y ↦ f (y - b)) lam x = b + TauCeti.proximalMap f lam (x - b) := by
  obtain ⟨hg_prop, hg_lsc, hg_conv⟩ := isWeaklyConvexEReal_comp_sub hf_prop hf_lsc hf_conv b
  have hf_gc : TauCeti.GeodesicallyConvex (-ρ) f := by
    rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hf_prop.ne_bot]
    convert hf_conv using 2
    ext p
    rw [show (-ρ / 2 * ‖p.1‖ ^ 2 : ℝ) = -(ρ / 2 * ‖p.1‖ ^ 2) by ring,
      EReal.coe_neg, sub_eq_add_neg, neg_neg]
  have hg_gc : TauCeti.GeodesicallyConvex (-ρ) (fun y ↦ f (y - b)) := by
    rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hg_prop.ne_bot]
    convert hg_conv using 2
    ext p
    rw [show (-ρ / 2 * ‖p.1‖ ^ 2 : ℝ) = -(ρ / 2 * ‖p.1‖ ^ 2) by ring,
      EReal.coe_neg, sub_eq_add_neg, neg_neg]
  have hf_uniq := TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    hf_prop hf_lsc hf_gc hlam (by linarith) (x - b)
  have hg_uniq := TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    hg_prop hg_lsc hg_gc hlam (by linarith) x
  have hf_prox := TauCeti.proximalMap_mem_of_nonempty hf_uniq.exists
  have hg_prox := TauCeti.proximalMap_mem_of_nonempty hg_uniq.exists
  have hshift_mem : b + TauCeti.proximalMap f lam (x - b) ∈
      TauCeti.moreauYosidaResolvent (fun y ↦ f (y - b)) lam x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    have hmin := (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.1 hf_prox) (mem_univ (z - b))
    dsimp only [mem_ofPred_eq] at hmin
    have h1 : x - (b + TauCeti.proximalMap f lam (x - b)) =
        (x - b) - TauCeti.proximalMap f lam (x - b) := by abel
    have h2 : x - z = (x - b) - (z - b) := by abel
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam, dist_eq_norm, dist_eq_norm,
      h1, add_sub_cancel_left]
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam, dist_eq_norm, dist_eq_norm, ← h2] at hmin
    exact hmin
  exact hg_uniq.unique hg_prox hshift_mem

/-- **Lemma 2.4 (real-valued weak convexity)**: Translating a $\rho$-weakly convex function
$f : H \to \mathbb{R}$ by $b \in H$ preserves $\rho$-weak convexity. -/
theorem isWeaklyConvex_comp_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {ρ : ℝ} (hf_wc : NonsmoothOptimization.IsWeaklyConvex ρ f) (b : H) :
    NonsmoothOptimization.IsWeaklyConvex ρ (fun y ↦ f (y - b)) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff] at hf_wc ⊢
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : (a • x + c • y) - b = a • (x - b) + c • (y - b) := by
    calc (a • x + c • y) - b
        = (a • x + c • y) - (a + c) • b := by rw [hac, one_smul]
      _ = a • (x - b) + c • (y - b) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hconv := hf_wc.2 (mem_univ (x - b)) (mem_univ (y - b)) ha hc hac
  simp only [smul_eq_mul] at hconv
  rw [half_norm_sq_sub_decomp ρ b (a • x + c • y), half_norm_sq_sub_decomp ρ b x,
    half_norm_sq_sub_decomp ρ b y, hsub]
  have haff : ρ * ⟪a • x + c • y, b⟫ - ρ / 2 * ‖b‖ ^ 2 =
      a * (ρ * ⟪x, b⟫ - ρ / 2 * ‖b‖ ^ 2) + c * (ρ * ⟪y, b⟫ - ρ / 2 * ‖b‖ ^ 2) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc ρ * (a * ⟪x, b⟫ + c * ⟪y, b⟫) - ρ / 2 * ‖b‖ ^ 2
        = ρ * (a * ⟪x, b⟫ + c * ⟪y, b⟫) - (a + c) * (ρ / 2 * ‖b‖ ^ 2) := by rw [hac, one_mul]
      _ = a * (ρ * ⟪x, b⟫ - ρ / 2 * ‖b‖ ^ 2) + c * (ρ * ⟪y, b⟫ - ρ / 2 * ‖b‖ ^ 2) := by ring
  linarith

/-- **Lemma 2.4 (real-valued proximal translation)**: For continuous $\rho$-weakly convex
$f : H \to \mathbb{R}$, $b \in H$, and $\lambda < 1/\rho$,
$\mathrm{prox}_{\lambda f(\cdot - b)}(x) = b + \mathrm{prox}_{\lambda f}(x - b)$. -/
theorem proximalMap_comp_sub_of_isWeaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {ρ : ℝ}
    (hf_cont : Continuous f) (hf_wc : NonsmoothOptimization.IsWeaklyConvex ρ f)
    {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : ρ * (lam : ℝ) < 1) (b x : H) :
    TauCeti.proximalMap (fun y ↦ (f (y - b) : EReal)) lam x =
      b + TauCeti.proximalMap (fun y ↦ (f y : EReal)) lam (x - b) := by
  refine proximalMap_comp_sub_of_isWeaklyConvexEReal
    (TauCeti.isProper_coe f)
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
    ?_ hlam hρlam b x
  intro p₁ hp₁ p₂ hp₂ a c ha hc hac
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hc' := (NonsmoothOptimization.isWeaklyConvex_iff.1 hf_wc).2
    (mem_univ p₁.1) (mem_univ p₂.1) ha hc hac
  simp only [smul_eq_mul] at hc'
  nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hc]

end Translation

/-! ### Proposition 2.5: Weak convexity and simplex reduction for `negWeightedL2InftySq` -/

section NegWeightedProx

/-- **Proposition 2.5 (Part 1)**: The function
$f(\mathbf{x}) = \max_{1 \le i \le N} (-\omega_i \|x_i\|^2)$ with $\omega_i > 0$ is
$\rho$-weakly convex with $\rho = 2 \max_{1 \le i \le N} \omega_i$. -/
theorem isWeaklyConvex_negWeightedL2InftySq {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) :
    NonsmoothOptimization.IsWeaklyConvex
      (2 * Finset.univ.sup' Finset.univ_nonempty ω)
      (negWeightedL2InftySq ω (n := n)) := by
  classical
  set ρ := 2 * Finset.univ.sup' Finset.univ_nonempty ω
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have hfun : (fun x : BlockSpace N n ↦ negWeightedL2InftySq ω x + (ρ / 2) * ‖x‖ ^ 2) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i (x : BlockSpace N n) ↦ -(ω i * ‖x i‖ ^ 2) + (ρ / 2) * ‖x‖ ^ 2) := by
    ext x
    simp only [Finset.sup'_apply]
    refine le_antisymm ?_
      (Finset.sup'_le _ _ fun i _ ↦ by linarith [le_negWeightedL2InftySq ω x i])
    have hle : negWeightedL2InftySq ω x ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -(ω i * ‖x i‖ ^ 2) + (ρ / 2) * ‖x‖ ^ 2) -
          (ρ / 2) * ‖x‖ ^ 2 := by
      rw [negWeightedL2InftySq_le_iff]
      intro i
      linarith [Finset.le_sup' (fun j ↦ -(ω j * ‖x j‖ ^ 2) + (ρ / 2) * ‖x‖ ^ 2)
        (Finset.mem_univ i)]
    linarith
  rw [hfun]
  refine Finset.sup'_induction
    (p := fun g : BlockSpace N n → ℝ ↦ ConvexOn ℝ Set.univ g)
    Finset.univ_nonempty
    (fun i (x : BlockSpace N n) ↦ -(ω i * ‖x i‖ ^ 2) + (ρ / 2) * ‖x‖ ^ 2)
    (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦ ?_
  have hdecomp : (fun x : BlockSpace N n ↦ -(ω i * ‖x i‖ ^ 2) + (ρ / 2) * ‖x‖ ^ 2) =
      fun x ↦ (ρ / 2 - ω i) * ‖x i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, (ρ / 2) * ‖x j‖ ^ 2 := by
    ext x
    rw [blockSpace_norm_sq, Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  rw [hdecomp]
  have hci : 0 ≤ ρ / 2 - ω i := by
    have hle : ω i ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
      Finset.le_sup' ω (Finset.mem_univ i)
    dsimp [ρ]; linarith
  have hcρ : 0 ≤ ρ / 2 := by
    have hle : ω i ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
      Finset.le_sup' ω (Finset.mem_univ i)
    have hωi := hω i
    dsimp [ρ]; linarith
  exact ((convexOn_block_norm_sq i).smul hci).add
    (convexOn_finset_sum _ _ fun j _ ↦ (convexOn_block_norm_sq j).smul hcρ)

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (c : ι → ℝ)
    (l : Filter ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_slope_weaklyConvexAuxObj {N : ℕ} (α muVec : Fin N → ℝ)
    (pBar d : EuclideanSpace ℝ (Fin N)) (hden : ∀ i, 1 - 2 * muVec i * pBar i ≠ 0) :
    Tendsto
      (fun t : ℝ ↦ (weaklyConvexAuxObj α muVec (pBar + t • d) -
        weaklyConvexAuxObj α muVec pBar) / t)
      (𝓝[>] 0) (𝓝 (∑ i : Fin N, (-α i / (1 - 2 * muVec i * pBar i) ^ 2) * d i)) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Tendsto
        (fun t : ℝ ↦ (α i * (pBar + t • d) i / (2 * muVec i * (pBar + t • d) i - 1) -
          α i * pBar i / (2 * muVec i * pBar i - 1)) / t)
        (𝓝[>] 0) (𝓝 ((-α i / (1 - 2 * muVec i * pBar i) ^ 2) * d i)) := by
    intro i _
    let denomFn : ℝ → ℝ := fun t ↦ (1 - 2 * muVec i * pBar i) *
      (1 - 2 * muVec i * (pBar i + t * d i))
    have hcont : Continuous denomFn :=
      continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))))
    have h0_ne : denomFn 0 ≠ 0 := by
      dsimp [denomFn]; simp only [zero_mul, add_zero]; exact mul_ne_zero (hden i) (hden i)
    have hlim_den : Tendsto (fun t : ℝ ↦ -α i * d i / denomFn t)
        (𝓝[>] 0) (𝓝 (-α i * d i / denomFn 0)) :=
      (tendsto_const_nhds.div (hcont.tendsto 0) h0_ne).mono_left nhdsWithin_le_nhds
    have hev_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, denomFn t ≠ 0 :=
      (hcont.continuousAt.eventually_ne h0_ne).filter_mono nhdsWithin_le_nhds
    have hev_eq : (fun t : ℝ ↦ (α i * (pBar + t • d) i / (2 * muVec i * (pBar + t • d) i - 1) -
          α i * pBar i / (2 * muVec i * pBar i - 1)) / t) =ᶠ[𝓝[>] 0]
        fun t : ℝ ↦ -α i * d i / denomFn t := by
      filter_upwards [self_mem_nhdsWithin, hev_ne] with t ht hne
      have ht_ne : t ≠ 0 := ne_of_gt ht
      have hd1 : 2 * muVec i * (pBar + t • d) i - 1 ≠ 0 := by
        intro h
        apply hne
        dsimp [denomFn]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
        have h2 : 1 - 2 * muVec i * (pBar i + t * d i) = 0 := by linarith
        rw [h2, mul_zero]
      have hd2 : 2 * muVec i * pBar i - 1 ≠ 0 := by
        intro h; apply hden i; linarith
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hd1 ⊢
      rw [div_sub_div _ _ hd1 hd2, div_div, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero hd1 hd2) ht_ne) hne]
      dsimp [denomFn]
      ring
    have hval : -α i * d i / denomFn 0 = (-α i / (1 - 2 * muVec i * pBar i) ^ 2) * d i := by
      dsimp [denomFn]
      simp only [zero_mul, add_zero]
      rw [← div_mul_eq_mul_div, sq]
    rw [← hval]
    exact hlim_den.congr' hev_eq.symm
  have hsum := tendsto_finset_sum_nhds (Finset.univ : Finset (Fin N)) _ _ _ hterm
  refine hsum.congr fun t ↦ ?_
  simp only [weaklyConvexAuxObj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]

private lemma block_complete_square_neg {n : ℕ} (ω_i mu_real p_i : ℝ) (hmu : 0 < mu_real)
    (hc : 1 - 2 * (mu_real * ω_i) * p_i ≠ 0) (x_i y_i : EuclideanSpace ℝ (Fin n)) :
    let yBar_i := (1 / (1 - 2 * (mu_real * ω_i) * p_i)) • x_i;
    -p_i * ω_i * ‖y_i‖ ^ 2 + ‖x_i - y_i‖ ^ 2 / (2 * mu_real) =
      (-p_i * ω_i * ‖yBar_i‖ ^ 2 + ‖x_i - yBar_i‖ ^ 2 / (2 * mu_real)) +
        ((1 - 2 * (mu_real * ω_i) * p_i) / (2 * mu_real)) * ‖yBar_i - y_i‖ ^ 2 := by
  intro yBar_i
  obtain ⟨u, rfl⟩ : ∃ u, x_i = (1 - 2 * (mu_real * ω_i) * p_i) • u :=
    ⟨(1 / (1 - 2 * (mu_real * ω_i) * p_i)) • x_i, by
      rw [smul_smul, mul_one_div_cancel hc, one_smul]⟩
  have hyBar_eq : yBar_i = u := by
    dsimp [yBar_i]; rw [smul_smul, one_div_mul_cancel hc, one_smul]
  rw [hyBar_eq]
  have hdiff_x :
      (1 - 2 * (mu_real * ω_i) * p_i) • u - u = (-2 * (mu_real * ω_i) * p_i) • u := by
    conv_lhs => rhs; rw [← one_smul ℝ u]
    rw [← sub_smul]; congr 1; ring
  have hy_decomp : ‖y_i‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, u - y_i⟫ + ‖u - y_i‖ ^ 2 := by
    have h1 : y_i = u - (u - y_i) := by abel
    conv_lhs => rw [h1]
    exact norm_sub_sq_real u (u - y_i)
  have hxy_decomp : ‖(1 - 2 * (mu_real * ω_i) * p_i) • u - y_i‖ ^ 2 =
      ‖(1 - 2 * (mu_real * ω_i) * p_i) • u - u‖ ^ 2 +
        2 * ⟪(1 - 2 * (mu_real * ω_i) * p_i) • u - u, u - y_i⟫ + ‖u - y_i‖ ^ 2 := by
    have h1 : (1 - 2 * (mu_real * ω_i) * p_i) • u - y_i =
        ((1 - 2 * (mu_real * ω_i) * p_i) • u - u) + (u - y_i) := by abel
    rw [h1]; exact norm_add_sq_real _ _
  rw [hy_decomp, hxy_decomp, hdiff_x, real_inner_smul_left]
  have hmu_ne : mu_real ≠ 0 := ne_of_gt hmu
  field_simp
  ring

/-- **Proposition 2.5 (Part 2)**: For $\omega_i > 0$ and $\mu < 1/\rho$, if
$\overline{p} \in \Delta_N$ maximizes $\phi(p) = \sum_{i=1}^N \frac{\alpha_i p_i}{2\mu_i p_i - 1}$
with $\mu_i = \mu \omega_i$ and $\alpha_i = \omega_i \|x_i\|^2$, then
$\mathrm{prox}_{\mu f}(\mathbf{x}) = \left(\frac{x_i}{1 - 2\mu_i \overline{p}_i}\right)_{i=1}^N$. -/
theorem proximalMap_negWeightedL2InftySq_eq {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {mu : ℝ≥0} (hmu_pos : 0 < mu)
    (hmu_lt : (mu : ℝ) * (2 * Finset.univ.sup' Finset.univ_nonempty ω) < 1)
    (x : BlockSpace N n) {pBar : EuclideanSpace ℝ (Fin N)}
    (hpBar_mem : pBar ∈ Optimization.stdSimplex (Fin N))
    (hpBar : IsMaxOn
      (weaklyConvexAuxObj (fun i ↦ ω i * ‖x i‖ ^ 2) (fun i ↦ (mu : ℝ) * ω i))
      (Optimization.stdSimplex (Fin N)) pBar) :
    TauCeti.proximalMap (fun z : BlockSpace N n ↦ (negWeightedL2InftySq ω z : EReal)) mu x =
      WithLp.toLp 2 (fun i : Fin N ↦ (1 / (1 - 2 * ((mu : ℝ) * ω i) * pBar i)) • x i) := by
  set ρ := 2 * Finset.univ.sup' Finset.univ_nonempty ω
  set muVec : Fin N → ℝ := fun i ↦ (mu : ℝ) * ω i
  set α : Fin N → ℝ := fun i ↦ ω i * ‖x i‖ ^ 2
  have hmu_real : 0 < (mu : ℝ) := NNReal.coe_pos.2 hmu_pos
  obtain ⟨hpBar_nonneg, hpBar_sum⟩ := Optimization.mem_stdSimplex_iff.1 hpBar_mem
  have hden_pos : ∀ i : Fin N, 0 < 1 - 2 * muVec i * pBar i := by
    intro i
    have hp_le : pBar i ≤ 1 := by
      rw [← hpBar_sum]
      exact Finset.single_le_sum (fun j _ ↦ hpBar_nonneg j) (Finset.mem_univ i)
    have hmui_pos : 0 < muVec i := mul_pos hmu_real (hω i)
    have h2mui : 2 * muVec i < 1 := by
      have hω_le : ω i ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
        Finset.le_sup' ω (Finset.mem_univ i)
      dsimp [muVec, ρ] at *
      nlinarith
    nlinarith
  set yBar : BlockSpace N n :=
    WithLp.toLp 2 (fun i : Fin N ↦ (1 / (1 - 2 * muVec i * pBar i)) • x i)
  have hgrad_eq : ∀ i : Fin N,
      -α i / (1 - 2 * muVec i * pBar i) ^ 2 = -(ω i * ‖yBar i‖ ^ 2) := by
    intro i
    have hnorm_yBar : ‖yBar i‖ ^ 2 = (1 / (1 - 2 * muVec i * pBar i)) ^ 2 * ‖x i‖ ^ 2 := by
      simp [yBar, norm_smul, mul_pow]
    rw [hnorm_yBar]
    dsimp [α]
    have hd := ne_of_gt (hden_pos i)
    field_simp
  have hmin_stat : negWeightedL2InftySq ω yBar ≤ ∑ i : Fin N, pBar i * (-(ω i * ‖yBar i‖ ^ 2)) := by
    rw [negWeightedL2InftySq_le_iff]
    intro j
    set ej : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hej_mem : ej ∈ Optimization.stdSimplex (Fin N) := by
      rw [Optimization.mem_stdSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [ej, Pi.single_apply]; split_ifs <;> norm_num
      · simp [ej]
    set d : EuclideanSpace ℝ (Fin N) := ej - pBar
    have hslope := tendsto_slope_weaklyConvexAuxObj α muVec pBar d
      (fun i ↦ ne_of_gt (hden_pos i))
    have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (weaklyConvexAuxObj α muVec (pBar + t • d) - weaklyConvexAuxObj α muVec pBar) / t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hpt_mem : pBar + t • d ∈ Optimization.stdSimplex (Fin N) := by
        have hconv := Optimization.convex_stdSimplex hpBar_mem hej_mem
          (sub_nonneg.2 (le_of_lt ht.2)) (le_of_lt ht.1) (sub_add_cancel 1 t)
        convert hconv using 1
        dsimp [d]; rw [sub_smul, one_smul, smul_sub]; abel
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hpBar hpt_mem)) (le_of_lt ht.1)
    have hlim_le : ∑ i : Fin N, (-α i / (1 - 2 * muVec i * pBar i) ^ 2) * d i ≤ 0 :=
      le_of_tendsto hslope hnonpos
    simp only [hgrad_eq, d, PiLp.sub_apply] at hlim_le
    have hej_sum : ∑ i : Fin N, -(ω i * ‖yBar i‖ ^ 2) * ej i = -(ω j * ‖yBar j‖ ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∑ i ∈ Finset.univ.erase j, -(ω i * ‖yBar i‖ ^ 2) * ej i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [ej, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, add_zero]
      simp [ej]
    have hsplit : ∑ i : Fin N, -(ω i * ‖yBar i‖ ^ 2) * (ej i - pBar i) =
        -(ω j * ‖yBar j‖ ^ 2) - ∑ i : Fin N, pBar i * (-(ω i * ‖yBar i‖ ^ 2)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hej_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hyBar_mem : yBar ∈
      TauCeti.moreauYosidaResolvent (fun z : BlockSpace N n ↦ (negWeightedL2InftySq ω z : EReal))
        mu x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro y
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hmu_pos, dist_eq_norm,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq_sum :
        ∑ i : Fin N, (-pBar i * ω i * ‖yBar i‖ ^ 2 + ‖x i - yBar i‖ ^ 2 / (2 * (mu : ℝ))) ≤
          ∑ i : Fin N, (-pBar i * ω i * ‖y i‖ ^ 2 + ‖x i - y i‖ ^ 2 / (2 * (mu : ℝ))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcs := block_complete_square_neg (ω i) (mu : ℝ) (pBar i) hmu_real
        (ne_of_gt (hden_pos i)) (x i) (y i)
      dsimp only at hcs
      have hnonneg : 0 ≤ ((1 - 2 * muVec i * pBar i) / (2 * (mu : ℝ))) * ‖yBar i - y i‖ ^ 2 :=
        mul_nonneg (div_nonneg (le_of_lt (hden_pos i)) (by linarith)) (sq_nonneg _)
      dsimp [yBar, muVec] at hnonneg ⊢
      linarith
    have hy_bound : ∑ i : Fin N, -pBar i * ω i * ‖y i‖ ^ 2 ≤ negWeightedL2InftySq ω y := by
      calc ∑ i : Fin N, -pBar i * ω i * ‖y i‖ ^ 2
          = ∑ i : Fin N, pBar i * (-(ω i * ‖y i‖ ^ 2)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin N, pBar i * negWeightedL2InftySq ω y :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (le_negWeightedL2InftySq ω y i) (hpBar_nonneg i)
        _ = (∑ i : Fin N, pBar i) * negWeightedL2InftySq ω y := (Finset.sum_mul _ _ _).symm
        _ = negWeightedL2InftySq ω y := by rw [hpBar_sum, one_mul]
    simp only [Finset.sum_add_distrib, ← Finset.sum_div] at hsq_sum
    have hnorm_yBar : ∑ i : Fin N, ‖x i - yBar i‖ ^ 2 = ‖x - yBar‖ ^ 2 := by
      simpa using (blockSpace_norm_sq (x - yBar)).symm
    have hnorm_y : ∑ i : Fin N, ‖x i - y i‖ ^ 2 = ‖x - y‖ ^ 2 := by
      simpa using (blockSpace_norm_sq (x - y)).symm
    rw [hnorm_yBar, hnorm_y] at hsq_sum
    have hyBar_eq : ∑ i : Fin N, -pBar i * ω i * ‖yBar i‖ ^ 2 =
        ∑ i : Fin N, pBar i * (-(ω i * ‖yBar i‖ ^ 2)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have huniq := NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex
    (isWeaklyConvex_negWeightedL2InftySq hω) (continuous_negWeightedL2InftySq ω)
    hmu_pos (by linarith [hmu_lt]) x
  exact huniq.unique (TauCeti.proximalMap_mem_of_nonempty huniq.exists) hyBar_mem

end NegWeightedProx

/-! ### Proposition 2.6: Explicit simplex maximizer and closed-form proximal operators -/

section WeaklyConvexSimplexClosedForm

/-- **Proposition 2.6 (zero-component case)**: If $\alpha_i \ge 0$ for all $i$ and
$\alpha_{i_0} = 0$, then the standard basis vector $e_{i_0} \in \Delta_N$ maximizes
$\phi(p) = \sum_{i=1}^N \frac{\alpha_i p_i}{2\mu_i p_i - 1}$ on $\Delta_N$. -/
theorem isMaxOn_weaklyConvexAuxObj_single_of_eq_zero {N : ℕ} {α muVec : Fin N → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hmu : ∀ i, 0 < muVec i ∧ muVec i < 1 / 2)
    {i₀ : Fin N} (hi₀ : α i₀ = 0) :
    IsMaxOn (weaklyConvexAuxObj α muVec) (Optimization.stdSimplex (Fin N))
      (WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))) := by
  intro p hp
  dsimp only [mem_ofPred_eq]
  obtain ⟨hp_nonneg, hp_sum⟩ := Optimization.mem_stdSimplex_iff.1 hp
  have hval_single : weaklyConvexAuxObj α muVec (WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))) = 0 := by
    rw [weaklyConvexAuxObj_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp [hi₀]
    · simp [Pi.single_eq_of_ne hi]
  rw [hval_single, weaklyConvexAuxObj_def]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hp_le : p i ≤ 1 := by
    rw [← hp_sum]
    exact Finset.single_le_sum (fun j _ ↦ hp_nonneg j) (Finset.mem_univ i)
  have hnum : 0 ≤ α i * p i := mul_nonneg (hα i) (hp_nonneg i)
  have hden : 2 * muVec i * p i - 1 ≤ 0 := by
    obtain ⟨h1, h2⟩ := hmu i
    nlinarith
  exact div_nonpos_of_nonneg_of_nonpos hnum hden

private theorem weaklyConvexThresholdPred_iff {N : ℕ} (α mu : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    weaklyConvexThresholdPred α mu σ i ↔
      ((∑ j : Fin N with (i : ℕ) ≤ (σ.symm j : ℕ), 1 / mu j) - 2) * Real.sqrt (α (σ i)) <
        ∑ j : Fin N with (i : ℕ) ≤ (σ.symm j : ℕ), Real.sqrt (α j) / mu j :=
  Iff.rfl

private theorem weaklyConvexThresholdIdx_def {N : ℕ} [NeZero N] (α mu : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) [inst : DecidablePred (weaklyConvexThresholdPred α mu σ)] :
    weaklyConvexThresholdIdx α mu σ =
      if h : (Finset.univ.filter (weaklyConvexThresholdPred α mu σ)).Nonempty then
        (Finset.univ.filter (weaklyConvexThresholdPred α mu σ)).min' h
      else
        ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ := by
  have hdef : weaklyConvexThresholdIdx α mu σ =
      if h : (@Finset.filter _ (weaklyConvexThresholdPred α mu σ) (Classical.decPred _)
          Finset.univ).Nonempty then
        (@Finset.filter _ (weaklyConvexThresholdPred α mu σ) (Classical.decPred _)
          Finset.univ).min' h
      else
        ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ := rfl
  have hinst : Classical.decPred (weaklyConvexThresholdPred α mu σ) = inst := Subsingleton.elim _ _
  subst hinst
  exact hdef

private theorem weaklyConvexSimplexSol_apply {N : ℕ} [NeZero N] (α mu : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    weaklyConvexSimplexSol α mu σ i =
      let k := weaklyConvexThresholdIdx α mu σ
      let denom := ∑ j : Fin N with (k : ℕ) ≤ (σ.symm j : ℕ), Real.sqrt (α j) / mu j
      let coeff := (∑ j : Fin N with (k : ℕ) ≤ (σ.symm j : ℕ), 1 / mu j) - 2
      if (σ.symm i : ℕ) < (k : ℕ) then 0
      else (1 / (2 * mu i)) * (1 - coeff * Real.sqrt (α i) / denom) :=
  rfl

/-- **Proposition 2.6 (threshold existence)**: The last index $N - 1$ always satisfies
`weaklyConvexThresholdPred α muVec σ`. -/
theorem weaklyConvexThresholdPred_last {N : ℕ} [NeZero N] {α muVec : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_pos : ∀ i, 0 < α i) :
    weaklyConvexThresholdPred α muVec σ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ := by
  set last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
  have hfilter : Finset.univ.filter (fun j : Fin N ↦ (last : ℕ) ≤ (σ.symm j : ℕ)) = {σ last} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, last]
    constructor
    · intro h
      have hlt : (σ.symm j : ℕ) < N := (σ.symm j).isLt
      have heq : σ.symm j = ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩ := by
        ext; dsimp; omega
      exact (Equiv.symm_apply_eq σ).1 heq
    · rintro rfl; simp
  rw [weaklyConvexThresholdPred_iff]
  simp only [hfilter, Finset.sum_singleton]
  have hsqrt : 0 < Real.sqrt (α (σ last)) := Real.sqrt_pos.2 (hα_pos (σ last))
  have h1 : (1 / muVec (σ last)) * Real.sqrt (α (σ last)) =
      Real.sqrt (α (σ last)) / muVec (σ last) := one_div_mul_eq_div _ _
  have h2 : ((1 / muVec (σ last)) - 2) * Real.sqrt (α (σ last)) =
      Real.sqrt (α (σ last)) / muVec (σ last) - 2 * Real.sqrt (α (σ last)) := by
    rw [sub_mul, h1]
  linarith [h2, mul_pos zero_lt_two hsqrt]

/-- **Proposition 2.6 (threshold minimality)**: `weaklyConvexThresholdIdx α muVec σ` is the
least index satisfying `weaklyConvexThresholdPred α muVec σ`. -/
theorem weaklyConvexThresholdIdx_spec {N : ℕ} [NeZero N] {α muVec : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_pos : ∀ i, 0 < α i) :
    weaklyConvexThresholdPred α muVec σ (weaklyConvexThresholdIdx α muVec σ) ∧
      ∀ i < weaklyConvexThresholdIdx α muVec σ, ¬ weaklyConvexThresholdPred α muVec σ i := by
  classical
  set S := Finset.univ.filter (weaklyConvexThresholdPred α muVec σ)
  have hS : S.Nonempty :=
    ⟨⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, weaklyConvexThresholdPred_last hα_pos⟩⟩
  have hk_eq : weaklyConvexThresholdIdx α muVec σ = S.min' hS := by
    rw [weaklyConvexThresholdIdx_def]
    split_ifs with hS'
    · rfl
    · exact False.elim (hS' hS)
  rw [hk_eq]
  refine ⟨(Finset.mem_filter.1 (S.min'_mem hS)).2, fun i hi hpred ↦ ?_⟩
  exact not_lt_of_ge (S.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpred⟩)) hi

/-- **Proposition 2.6 (simplex feasibility)**: The closed-form vector
`weaklyConvexSimplexSol α muVec σ` belongs to `Optimization.stdSimplex (Fin N)`. -/
theorem weaklyConvexSimplexSol_mem_stdSimplex {N : ℕ} [NeZero N] {α muVec : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_pos : ∀ i, 0 < α i) (hσ : Antitone (α ∘ σ))
    (hmu : ∀ i, 0 < muVec i ∧ muVec i < 1 / 2) :
    weaklyConvexSimplexSol α muVec σ ∈ Optimization.stdSimplex (Fin N) := by
  set k := weaklyConvexThresholdIdx α muVec σ
  set S_k := Finset.univ.filter (fun j : Fin N ↦ (k : ℕ) ≤ (σ.symm j : ℕ))
  set denom := ∑ j ∈ S_k, Real.sqrt (α j) / muVec j
  set coeff := (∑ j ∈ S_k, 1 / muVec j) - 2
  have hk_mem : σ k ∈ S_k := by simp [S_k]
  have hdenom_pos : 0 < denom :=
    Finset.sum_pos (fun j _ ↦ div_pos (Real.sqrt_pos.2 (hα_pos j)) (hmu j).1) ⟨σ k, hk_mem⟩
  have hcoeff_pos : 0 < coeff := by
    have h1 : 1 / muVec (σ k) ≤ ∑ j ∈ S_k, 1 / muVec j :=
      Finset.single_le_sum (fun j _ ↦ one_div_nonneg.2 (le_of_lt (hmu j).1)) hk_mem
    have h2 : 2 < 1 / muVec (σ k) := by
      have hlt := (hmu (σ k)).2
      have hpos := (hmu (σ k)).1
      rw [lt_div_iff₀ hpos]; linarith
    dsimp [coeff]; linarith
  have hk_pred : coeff * Real.sqrt (α (σ k)) < denom :=
    (weaklyConvexThresholdIdx_spec hα_pos).1
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [weaklyConvexSimplexSol_apply]
    dsimp only
    split_ifs with hlt
    · exact le_rfl
    · have hle_k : k ≤ σ.symm i := not_lt.1 hlt
      have hα_le : α i ≤ α (σ k) := by
        simpa using hσ hle_k
      have hsqrt_le : Real.sqrt (α i) ≤ Real.sqrt (α (σ k)) := Real.sqrt_le_sqrt hα_le
      have hnum_lt : coeff * Real.sqrt (α i) < denom :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hcoeff_pos)) hk_pred
      have hratio_le : coeff * Real.sqrt (α i) / denom ≤ 1 :=
        (div_le_one hdenom_pos).2 (le_of_lt hnum_lt)
      exact mul_nonneg (one_div_nonneg.2 (by linarith [(hmu i).1])) (sub_nonneg.2 hratio_le)
  · simp only [weaklyConvexSimplexSol_apply]
    have hsplit : ∑ i : Fin N,
        (if (σ.symm i : ℕ) < (k : ℕ) then (0 : ℝ)
         else (1 / (2 * muVec i)) * (1 - coeff * Real.sqrt (α i) / denom)) =
        ∑ i ∈ S_k, (1 / (2 * muVec i)) * (1 - coeff * Real.sqrt (α i) / denom) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin N ↦ (k : ℕ) ≤ (σ.symm i : ℕ))]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (k : ℕ) ≤ (σ.symm i : ℕ)),
          (if (σ.symm i : ℕ) < (k : ℕ) then (0 : ℝ)
           else (1 / (2 * muVec i)) * (1 - coeff * Real.sqrt (α i) / denom)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hlt : (σ.symm i : ℕ) < (k : ℕ) :=
            lt_of_not_ge (Finset.mem_filter.1 hi).2
          exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact ite_eq_right_iff.mpr fun hlt ↦
        False.elim (not_lt_of_ge (Finset.mem_filter.1 hi).2 hlt)
    rw [hsplit]
    have halg : ∑ i ∈ S_k, (1 / (2 * muVec i)) * (1 - coeff * Real.sqrt (α i) / denom) =
        (1 / 2) * ((∑ i ∈ S_k, 1 / muVec i) -
          (coeff / denom) * ∑ i ∈ S_k, Real.sqrt (α i) / muVec i) := by
      calc ∑ i ∈ S_k, (1 / (2 * muVec i)) * (1 - coeff * Real.sqrt (α i) / denom)
          = ∑ i ∈ S_k, ((1 / 2) * (1 / muVec i) -
              (1 / 2) * ((coeff / denom) * (Real.sqrt (α i) / muVec i))) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (1 / 2) * ((∑ i ∈ S_k, 1 / muVec i) -
              (coeff / denom) * ∑ i ∈ S_k, Real.sqrt (α i) / muVec i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
              ← mul_sub]
    rw [halg]
    change (1 / 2) * ((∑ i ∈ S_k, 1 / muVec i) - (coeff / denom) * denom) = 1
    rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos)]
    dsimp [coeff]; ring

private lemma concave_term_id {α_i M pBar_i p_i : ℝ}
    (hpBar : 1 - 2 * M * pBar_i ≠ 0) (hp : 1 - 2 * M * p_i ≠ 0) :
    α_i * pBar_i / (2 * M * pBar_i - 1) - α_i * p_i / (2 * M * p_i - 1) -
        (pBar_i - p_i) * (-α_i / (1 - 2 * M * pBar_i) ^ 2) =
      2 * M * α_i * (p_i - pBar_i) ^ 2 /
        ((1 - 2 * M * pBar_i) ^ 2 * (1 - 2 * M * p_i)) := by
  have hd1 : 2 * M * pBar_i - 1 ≠ 0 := by intro h; apply hpBar; linarith
  have hd2 : 2 * M * p_i - 1 ≠ 0 := by intro h; apply hp; linarith
  have hd3 : (1 - 2 * M * pBar_i) ^ 2 ≠ 0 := pow_ne_zero 2 hpBar
  have hd4 : (1 - 2 * M * pBar_i) ^ 2 * (1 - 2 * M * p_i) ≠ 0 := mul_ne_zero hd3 hp
  rw [div_sub_div _ _ hd1 hd2, mul_div_assoc', div_sub_div _ _ (mul_ne_zero hd1 hd2) hd3,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4]
  ring

private lemma concave_term_ineq {α_i M pBar_i p_i : ℝ} (hα : 0 < α_i) (hM : 0 < M)
    (hpBar : 0 < 1 - 2 * M * pBar_i) (hp : 0 < 1 - 2 * M * p_i) :
    (pBar_i - p_i) * (-α_i / (1 - 2 * M * pBar_i) ^ 2) ≤
      α_i * pBar_i / (2 * M * pBar_i - 1) - α_i * p_i / (2 * M * p_i - 1) := by
  have hid := concave_term_id (α_i := α_i) (ne_of_gt hpBar) (ne_of_gt hp)
  have hrhs : 0 ≤ 2 * M * α_i * (p_i - pBar_i) ^ 2 /
      ((1 - 2 * M * pBar_i) ^ 2 * (1 - 2 * M * p_i)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hα)) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (le_of_lt hp))
  linarith

private lemma kkt_sum_nonneg_weaklyConvexSimplexSol {N : ℕ} [NeZero N]
    {α muVec : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (hα_pos : ∀ i, 0 < α i)
    (hσ : Antitone (α ∘ σ)) (hmu : ∀ i, 0 < muVec i ∧ muVec i < 1 / 2)
    {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ Optimization.stdSimplex (Fin N)) :
    0 ≤ ∑ i : Fin N,
      (weaklyConvexSimplexSol α muVec σ i - p i) *
        (-α i / (1 - 2 * muVec i * weaklyConvexSimplexSol α muVec σ i) ^ 2) := by
  set pBar := weaklyConvexSimplexSol α muVec σ
  set k := weaklyConvexThresholdIdx α muVec σ
  set S_k := Finset.univ.filter (fun j : Fin N ↦ (k : ℕ) ≤ (σ.symm j : ℕ))
  set denom := ∑ j ∈ S_k, Real.sqrt (α j) / muVec j
  set coeff := (∑ j ∈ S_k, 1 / muVec j) - 2
  have hk_mem : σ k ∈ S_k := by simp [S_k]
  have hdenom_pos : 0 < denom :=
    Finset.sum_pos (fun j _ ↦ div_pos (Real.sqrt_pos.2 (hα_pos j)) (hmu j).1) ⟨σ k, hk_mem⟩
  have hcoeff_pos : 0 < coeff := by
    have h1 : 1 / muVec (σ k) ≤ ∑ j ∈ S_k, 1 / muVec j :=
      Finset.single_le_sum (fun j _ ↦ one_div_nonneg.2 (le_of_lt (hmu j).1)) hk_mem
    have h2 : 2 < 1 / muVec (σ k) := by
      have hlt := (hmu (σ k)).2
      have hpos := (hmu (σ k)).1
      rw [lt_div_iff₀ hpos]; linarith
    dsimp [coeff]; linarith
  obtain ⟨_, hpBar_sum⟩ :=
    Optimization.mem_stdSimplex_iff.1 (weaklyConvexSimplexSol_mem_stdSimplex hα_pos hσ hmu)
  obtain ⟨hp_nonneg, hp_sum⟩ := Optimization.mem_stdSimplex_iff.1 hp
  set tau : ℝ := -(denom ^ 2 / coeff ^ 2)
  have hkkt_grad : ∀ i : Fin N,
      (¬ (σ.symm i : ℕ) < (k : ℕ) → -α i / (1 - 2 * muVec i * pBar i) ^ 2 = tau) ∧
      ((σ.symm i : ℕ) < (k : ℕ) → -α i / (1 - 2 * muVec i * pBar i) ^ 2 ≤ tau) := by
    intro i
    refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · have hpBar_i : pBar i = (1 / (2 * muVec i)) * (1 - coeff * Real.sqrt (α i) / denom) := by
        simp only [pBar, weaklyConvexSimplexSol_apply]
        exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (hge hlt)
      have h1 : 1 - 2 * muVec i * pBar i = coeff * Real.sqrt (α i) / denom := by
        rw [hpBar_i]
        have hmu_ne : muVec i ≠ 0 := ne_of_gt (hmu i).1
        field_simp
        ring
      rw [h1]
      have hsqrt_sq : Real.sqrt (α i) ^ 2 = α i := Real.sq_sqrt (le_of_lt (hα_pos i))
      have hα_ne : α i ≠ 0 := ne_of_gt (hα_pos i)
      have hc_ne : coeff ≠ 0 := ne_of_gt hcoeff_pos
      have hd_ne : denom ≠ 0 := ne_of_gt hdenom_pos
      dsimp [tau]
      calc -α i / (coeff * Real.sqrt (α i) / denom) ^ 2
          = -α i * denom ^ 2 / (coeff ^ 2 * Real.sqrt (α i) ^ 2) := by field_simp
        _ = -α i * denom ^ 2 / (coeff ^ 2 * α i) := by rw [hsqrt_sq]
        _ = -(denom ^ 2 / coeff ^ 2) := by field_simp
    · have hpBar_i : pBar i = 0 := by
        simp only [pBar, weaklyConvexSimplexSol_apply]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
      rw [hpBar_i]
      simp only [mul_zero, sub_zero, one_pow, div_one]
      have hk_pos : 0 < (k : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlt
      set kPred : Fin N := ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      have hkPred_lt : kPred < k := by
        change (k : ℕ) - 1 < (k : ℕ); omega
      have hnot_pred : ¬ weaklyConvexThresholdPred α muVec σ kPred :=
        (weaklyConvexThresholdIdx_spec hα_pos).2 kPred hkPred_lt
      rw [weaklyConvexThresholdPred_iff, not_lt] at hnot_pred
      set S_pred := Finset.univ.filter (fun j : Fin N ↦ (kPred : ℕ) ≤ (σ.symm j : ℕ))
      have hS_pred : S_pred = insert (σ kPred) S_k := by
        ext j
        simp only [S_pred, S_k, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          by_cases heq : (σ.symm j : ℕ) = (kPred : ℕ)
          · left; exact (Equiv.symm_apply_eq σ).1 (Fin.ext heq)
          · right; dsimp [kPred] at hle heq; omega
        · rintro (rfl | hle)
          · simp
          · dsimp [kPred]; omega
      have hnot_mem : σ kPred ∉ S_k := by
        simp only [S_k, Finset.mem_filter, Finset.mem_univ, true_and, σ.symm_apply_apply,
          kPred, not_le]
        omega
      have hsum1 : ∑ j ∈ S_pred, Real.sqrt (α j) / muVec j =
          Real.sqrt (α (σ kPred)) / muVec (σ kPred) + denom := by
        rw [hS_pred, Finset.sum_insert hnot_mem]
      have hsum2 : ∑ j ∈ S_pred, 1 / muVec j =
          1 / muVec (σ kPred) + ∑ j ∈ S_k, 1 / muVec j := by
        rw [hS_pred, Finset.sum_insert hnot_mem]
      rw [hsum1, hsum2] at hnot_pred
      have hbound : denom ≤ coeff * Real.sqrt (α (σ kPred)) := by
        have hstep : (1 / muVec (σ kPred) + (∑ j ∈ S_k, 1 / muVec j) - 2) *
              Real.sqrt (α (σ kPred)) =
            Real.sqrt (α (σ kPred)) / muVec (σ kPred) + coeff * Real.sqrt (α (σ kPred)) := by
          dsimp [coeff]; ring
        linarith
      have hi_le_pred : σ.symm i ≤ kPred := by
        change (σ.symm i : ℕ) ≤ (k : ℕ) - 1; omega
      have hα_le : α (σ kPred) ≤ α i := by
        simpa using hσ hi_le_pred
      have hdenom_le : denom ≤ coeff * Real.sqrt (α i) :=
        hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hα_le) (le_of_lt hcoeff_pos))
      have hsq : denom ^ 2 ≤ (coeff * Real.sqrt (α i)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hdenom_pos) hdenom_le 2
      have hsq' : denom ^ 2 ≤ coeff ^ 2 * α i := by
        calc denom ^ 2 ≤ (coeff * Real.sqrt (α i)) ^ 2 := hsq
          _ = coeff ^ 2 * Real.sqrt (α i) ^ 2 := by ring
          _ = coeff ^ 2 * α i := by rw [Real.sq_sqrt (le_of_lt (hα_pos i))]
      have hdiv : denom ^ 2 / coeff ^ 2 ≤ α i :=
        (div_le_iff₀' (sq_pos_of_pos hcoeff_pos)).2 hsq'
      dsimp [tau]; linarith
  have hterm : ∀ i : Fin N,
      0 ≤ (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2 - tau) := by
    intro i
    by_cases hlt : (σ.symm i : ℕ) < (k : ℕ)
    · have hpBar_i : pBar i = 0 := by
        simp only [pBar, weaklyConvexSimplexSol_apply]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
      have hle : -α i / (1 - 2 * muVec i * 0) ^ 2 ≤ tau := by
        simpa [hpBar_i] using (hkkt_grad i).2 hlt
      rw [hpBar_i, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (hp_nonneg i)) (sub_nonpos.2 hle)
    · rw [(hkkt_grad i).1 hlt, sub_self, mul_zero]
  have hsum0 : 0 ≤ ∑ i : Fin N, (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2 - tau) :=
    Finset.sum_nonneg fun i _ ↦ hterm i
  have hsplit : ∑ i : Fin N, (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2 - tau) =
      (∑ i : Fin N, (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2)) -
        tau * ((∑ i : Fin N, pBar i) - (∑ i : Fin N, p i)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hpBar_sum, hp_sum, sub_self, mul_zero, sub_zero] at hsum0
  exact hsum0

/-- **Proposition 2.6 (global optimality)**: When $\alpha_i > 0$ for all $i$ and $\sigma$ sorts
$\alpha$ in nonincreasing order, `weaklyConvexSimplexSol α muVec σ` maximizes
`weaklyConvexAuxObj α muVec` over `Optimization.stdSimplex (Fin N)`. -/
theorem isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol {N : ℕ} [NeZero N]
    {α muVec : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (hα_pos : ∀ i, 0 < α i)
    (hσ : Antitone (α ∘ σ)) (hmu : ∀ i, 0 < muVec i ∧ muVec i < 1 / 2) :
    IsMaxOn (weaklyConvexAuxObj α muVec) (Optimization.stdSimplex (Fin N))
      (weaklyConvexSimplexSol α muVec σ) := by
  set pBar := weaklyConvexSimplexSol α muVec σ
  obtain ⟨hpBar_nonneg, hpBar_sum⟩ :=
    Optimization.mem_stdSimplex_iff.1 (weaklyConvexSimplexSol_mem_stdSimplex hα_pos hσ hmu)
  have hden_pBar : ∀ i : Fin N, 0 < 1 - 2 * muVec i * pBar i := by
    intro i
    have hp_le : pBar i ≤ 1 := by
      rw [← hpBar_sum]
      exact Finset.single_le_sum (fun j _ ↦ hpBar_nonneg j) (Finset.mem_univ i)
    obtain ⟨h1, h2⟩ := hmu i
    nlinarith
  intro p hp
  dsimp only [mem_ofPred_eq]
  obtain ⟨hp_nonneg, hp_sum⟩ := Optimization.mem_stdSimplex_iff.1 hp
  have hden_p : ∀ i : Fin N, 0 < 1 - 2 * muVec i * p i := by
    intro i
    have hp_le : p i ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun j _ ↦ hp_nonneg j) (Finset.mem_univ i)
    obtain ⟨h1, h2⟩ := hmu i
    nlinarith
  have hkkt_sum : 0 ≤ ∑ i : Fin N, (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2) :=
    kkt_sum_nonneg_weaklyConvexSimplexSol hα_pos hσ hmu hp
  have hdiff : ∑ i : Fin N, (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2) ≤
      weaklyConvexAuxObj α muVec pBar - weaklyConvexAuxObj α muVec p := by
    simp only [weaklyConvexAuxObj_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      concave_term_ineq (hα_pos i) (hmu i).1 (hden_pBar i) (hden_p i)
  linarith [hkkt_sum, hdiff]

/-- **Proposition 2.6 (uniqueness)**: When $\alpha_i > 0$ for all $i$,
`weaklyConvexSimplexSol α muVec σ` is the unique maximizer of `weaklyConvexAuxObj α muVec` on
`Optimization.stdSimplex (Fin N)`. -/
theorem eq_weaklyConvexSimplexSol_of_isMaxOn {N : ℕ} [NeZero N] {α muVec : Fin N → ℝ}
    {σ : Equiv.Perm (Fin N)} (hα_pos : ∀ i, 0 < α i) (hσ : Antitone (α ∘ σ))
    (hmu : ∀ i, 0 < muVec i ∧ muVec i < 1 / 2) {p : EuclideanSpace ℝ (Fin N)}
    (hp_mem : p ∈ Optimization.stdSimplex (Fin N))
    (hp_max : IsMaxOn (weaklyConvexAuxObj α muVec) (Optimization.stdSimplex (Fin N)) p) :
    p = weaklyConvexSimplexSol α muVec σ := by
  set pBar := weaklyConvexSimplexSol α muVec σ
  have hpBar_mem := weaklyConvexSimplexSol_mem_stdSimplex hα_pos hσ hmu
  have hpBar_max := isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol hα_pos hσ hmu
  obtain ⟨hpBar_nonneg, hpBar_sum⟩ := Optimization.mem_stdSimplex_iff.1 hpBar_mem
  obtain ⟨hp_nonneg, hp_sum⟩ := Optimization.mem_stdSimplex_iff.1 hp_mem
  have hden_pBar : ∀ i : Fin N, 0 < 1 - 2 * muVec i * pBar i := by
    intro i
    have hp_le : pBar i ≤ 1 := by
      rw [← hpBar_sum]
      exact Finset.single_le_sum (fun j _ ↦ hpBar_nonneg j) (Finset.mem_univ i)
    obtain ⟨h1, h2⟩ := hmu i; nlinarith
  have hden_p : ∀ i : Fin N, 0 < 1 - 2 * muVec i * p i := by
    intro i
    have hp_le : p i ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun j _ ↦ hp_nonneg j) (Finset.mem_univ i)
    obtain ⟨h1, h2⟩ := hmu i; nlinarith
  have heq_val : weaklyConvexAuxObj α muVec pBar = weaklyConvexAuxObj α muVec p :=
    le_antisymm (hp_max hpBar_mem) (hpBar_max hp_mem)
  have hkkt : 0 ≤ ∑ i : Fin N, (pBar i - p i) * (-α i / (1 - 2 * muVec i * pBar i) ^ 2) :=
    kkt_sum_nonneg_weaklyConvexSimplexSol hα_pos hσ hmu hp_mem
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ 2 * muVec i * α i * (p i - pBar i) ^ 2 /
        ((1 - 2 * muVec i * pBar i) ^ 2 * (1 - 2 * muVec i * p i)) := by
    intro i _
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by linarith [(hmu i).1]) (le_of_lt (hα_pos i))) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (le_of_lt (hden_p i)))
  have hsum_le : ∑ i : Fin N,
      2 * muVec i * α i * (p i - pBar i) ^ 2 /
        ((1 - 2 * muVec i * pBar i) ^ 2 * (1 - 2 * muVec i * p i)) ≤ 0 := by
    simp only [← concave_term_id (ne_of_gt (hden_pBar _)) (ne_of_gt (hden_p _)),
      Finset.sum_sub_distrib, ← weaklyConvexAuxObj_def]
    linarith [heq_val, hkkt]
  have hsum_zero : ∑ i : Fin N,
      2 * muVec i * α i * (p i - pBar i) ^ 2 /
        ((1 - 2 * muVec i * pBar i) ^ 2 * (1 - 2 * muVec i * p i)) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg hterm_nonneg)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum_zero
  ext i
  have hi := hall_zero i (Finset.mem_univ i)
  have hnum_zero : 2 * muVec i * α i * (p i - pBar i) ^ 2 = 0 :=
    (div_eq_zero_iff.1 hi).resolve_right
      (mul_ne_zero (pow_ne_zero 2 (ne_of_gt (hden_pBar i))) (ne_of_gt (hden_p i)))
  have hsq_zero : (p i - pBar i) ^ 2 = 0 :=
    (mul_eq_zero.1 hnum_zero).resolve_left
      (mul_ne_zero (by linarith [(hmu i).1]) (ne_of_gt (hα_pos i)))
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero)

/-- **Closed-form proximal operator of `negWeightedL2InftySq`**: When $x_i \neq 0$ for all $i$
and $\sigma$ sorts $\alpha_i = \omega_i \|x_i\|^2$ in nonincreasing order,
$\mathrm{prox}_{\mu f}(\mathbf{x}) = \left(\frac{x_i}{1 - 2\mu_i \overline{p}_i}\right)_{i=1}^N$. -/
theorem proximalMap_negWeightedL2InftySq_closed_form {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {mu : ℝ≥0} (hmu_pos : 0 < mu)
    (hmu_lt : (mu : ℝ) * (2 * Finset.univ.sup' Finset.univ_nonempty ω) < 1)
    (x : BlockSpace N n) (hx : ∀ i, x i ≠ 0) {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone ((fun i ↦ ω i * ‖x i‖ ^ 2) ∘ σ)) :
    let muVec : Fin N → ℝ := fun i ↦ (mu : ℝ) * ω i
    let pBar := weaklyConvexSimplexSol (fun i ↦ ω i * ‖x i‖ ^ 2) muVec σ
    TauCeti.proximalMap (fun z : BlockSpace N n ↦ (negWeightedL2InftySq ω z : EReal)) mu x =
      WithLp.toLp 2 (fun i : Fin N ↦ (1 / (1 - 2 * muVec i * pBar i)) • x i) := by
  intro muVec pBar
  have hα_pos : ∀ i : Fin N, 0 < ω i * ‖x i‖ ^ 2 :=
    fun i ↦ mul_pos (hω i) (sq_pos_of_pos (norm_pos_iff.2 (hx i)))
  have hmu_bnd : ∀ i : Fin N, 0 < muVec i ∧ muVec i < 1 / 2 := by
    intro i
    have hω_le : ω i ≤ Finset.univ.sup' Finset.univ_nonempty ω :=
      Finset.le_sup' ω (Finset.mem_univ i)
    have hmu_real : 0 < (mu : ℝ) := NNReal.coe_pos.2 hmu_pos
    refine ⟨mul_pos hmu_real (hω i), ?_⟩
    dsimp [muVec]; nlinarith
  exact proximalMap_negWeightedL2InftySq_eq hω hmu_pos hmu_lt x
    (weaklyConvexSimplexSol_mem_stdSimplex hα_pos hσ hmu_bnd)
    (isMaxOn_weaklyConvexAuxObj_weaklyConvexSimplexSol hα_pos hσ hmu_bnd)

/-- **Simplex-reduced proximal operator of `negWeightedL2InftySqShift`**: Combining Lemma 2.4
and Proposition 2.5 gives $\mathrm{prox}_{\mu g}(\mathbf{x}) = \mathbf{u} +
\left(\frac{x_i - u_i}{1 - 2\mu_i \overline{p}_i}\right)_{i=1}^N$ for any maximizer
$\overline{p} \in \Delta_N$ with $\alpha_i = \omega_i \|x_i - u_i\|^2$. -/
theorem proximalMap_negWeightedL2InftySqShift_eq {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {mu : ℝ≥0} (hmu_pos : 0 < mu)
    (hmu_lt : (mu : ℝ) * (2 * Finset.univ.sup' Finset.univ_nonempty ω) < 1)
    (u x : BlockSpace N n) {pBar : EuclideanSpace ℝ (Fin N)}
    (hpBar_mem : pBar ∈ Optimization.stdSimplex (Fin N))
    (hpBar : IsMaxOn
      (weaklyConvexAuxObj (fun i ↦ ω i * ‖x i - u i‖ ^ 2) (fun i ↦ (mu : ℝ) * ω i))
      (Optimization.stdSimplex (Fin N)) pBar) :
    TauCeti.proximalMap
        (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) mu x =
      u + WithLp.toLp 2
        (fun i : Fin N ↦ (1 / (1 - 2 * ((mu : ℝ) * ω i) * pBar i)) • (x i - u i)) := by
  have hfun : (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) =
      fun z ↦ (negWeightedL2InftySq ω (z - u) : EReal) := rfl
  rw [hfun, proximalMap_comp_sub_of_isWeaklyConvex
    (continuous_negWeightedL2InftySq ω)
    (isWeaklyConvex_negWeightedL2InftySq hω)
    hmu_pos
    (by simpa [mul_comm] using hmu_lt)
    u x]
  congr 1
  exact proximalMap_negWeightedL2InftySq_eq hω hmu_pos hmu_lt (x - u) hpBar_mem hpBar

/-- **Closed-form proximal operator of `negWeightedL2InftySqShift`**: When $x_i \neq u_i$ for all
$i$ and $\sigma$ sorts $\alpha_i = \omega_i \|x_i - u_i\|^2$ in nonincreasing order,
$\mathrm{prox}_{\mu g}(\mathbf{x}) = \mathbf{u} +
\left(\frac{x_i - u_i}{1 - 2\mu_i \overline{p}_i}\right)_{i=1}^N$. -/
theorem proximalMap_negWeightedL2InftySqShift_closed_form {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 < ω i) {mu : ℝ≥0} (hmu_pos : 0 < mu)
    (hmu_lt : (mu : ℝ) * (2 * Finset.univ.sup' Finset.univ_nonempty ω) < 1)
    (u x : BlockSpace N n) (hx : ∀ i, x i ≠ u i) {σ : Equiv.Perm (Fin N)}
    (hσ : Antitone ((fun i ↦ ω i * ‖x i - u i‖ ^ 2) ∘ σ)) :
    let muVec : Fin N → ℝ := fun i ↦ (mu : ℝ) * ω i
    let pBar := weaklyConvexSimplexSol (fun i ↦ ω i * ‖x i - u i‖ ^ 2) muVec σ
    TauCeti.proximalMap
        (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) mu x =
      u + WithLp.toLp 2
        (fun i : Fin N ↦ (1 / (1 - 2 * muVec i * pBar i)) • (x i - u i)) := by
  intro muVec pBar
  have hfun : (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) =
      fun z ↦ (negWeightedL2InftySq ω (z - u) : EReal) := rfl
  rw [hfun, proximalMap_comp_sub_of_isWeaklyConvex
    (continuous_negWeightedL2InftySq ω)
    (isWeaklyConvex_negWeightedL2InftySq hω)
    hmu_pos
    (by simpa [mul_comm] using hmu_lt)
    u x]
  congr 1
  exact proximalMap_negWeightedL2InftySq_closed_form hω hmu_pos hmu_lt (x - u)
    (fun i ↦ sub_ne_zero.2 (hx i)) hσ

end WeaklyConvexSimplexClosedForm

end Papers.arxiv_2609_30237
