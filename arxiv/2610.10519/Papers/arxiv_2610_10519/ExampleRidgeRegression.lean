module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/


public import Papers.arxiv_2610_10519.ConditionalSupportBound

/-!
# Proposition 4.6: Memorization Lower Bound for Ridge Regression

This module formalizes Proposition 4.6 (`\label{prop:ridge-regression}`,
`section_examples-disc.tex` lines 103–142, `appendix_example_proofs.tex` lines 149–202) of Radić,
Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`).

## Main declarations

* `Papers.«arxiv-2610.10519».IsRidgeMinimizer`: variational characterization of the
  $\ell_2$-regularized
  least-squares minimizer.
* `Papers.«arxiv-2610.10519».ridgeClosedForm` and
  `Papers.«arxiv-2610.10519».isRidgeMinimizer_ridgeClosedForm`: closed-form coordinatewise
  minimizer on one-hot datasets.
* `Papers.«arxiv-2610.10519».ridgeRegression_memorization_lb`: lower bound
  $I(M; S) \ge \frac{n}{8}(\log 3 - h(\beta_3) - \beta_3 \log 2)$ together with the bare
  mutual information $I(M; S)_{\mathrm{bare}} = 0$.

## Source correspondence

* `section_examples-disc.tex`:
  - `\label{prop:ridge-regression}` (Proposition 4.6, lines 103–142).
* `appendix_example_proofs.tex`:
  - Proof of Proposition 4.6 (lines 149–202).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_10519

/-! ### 4. Proposition 4.6 — Ridge regression (`\label{prop:ridge-regression}`) -/

section RidgeRegression

private lemma filter_replicate_eq {α : Type*} (p : α → Prop) [DecidablePred p]
    (k : ℕ) (x : α) :
    (Multiset.replicate k x).filter p = if p x then Multiset.replicate k x else 0 := by
  by_cases hx : p x
  · rw [ite_eq_left hx, Multiset.filter_eq_self]
    intro y hy
    rw [(Multiset.mem_replicate.1 hy).2]
    exact hx
  · rw [ite_eq_right hx, Multiset.filter_eq_nil]
    intro y hy
    rw [(Multiset.mem_replicate.1 hy).2]
    exact hx

/-- **Ridge regression objective minimizer (`section_examples-disc.tex` lines 104–114)**:
$w \in \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) minimizes
$\frac{1}{2}\sum_{(x, y) \in D} (\langle w, x \rangle - y)^2 + \frac{\lambda}{2} \|w\|_2^2$
among all $w' \in \mathbb{R}^d$. -/
def IsRidgeMinimizer {d : ℕ} (lam : ℝ)
    (D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ))
    (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w' : EuclideanSpace ℝ (Fin d),
    (1 / 2 : ℝ) * ((D.map fun p ↦ (@inner ℝ _ _ w p.1 - p.2) ^ 2).sum) +
        (lam / 2) * ‖w‖ ^ 2 ≤
      (1 / 2 : ℝ) * ((D.map fun p ↦ (@inner ℝ _ _ w' p.1 - p.2) ^ 2).sum) +
        (lam / 2) * ‖w'‖ ^ 2

/-- Closed-form one-hot ridge regression solution
$w_a = T_a(D) / (N_a(D) + \lambda)$ (`appendix_example_proofs.tex` lines 153–156). -/
noncomputable def ridgeClosedForm {d : ℕ} (lam : ℝ)
    (D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun a : Fin d ↦
    let N_a : ℝ := ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).card : ℝ)
    let T_a : ℝ := ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map Prod.snd).sum
    T_a / (N_a + lam)

/-- On any one-hot dataset $D$ (`∀ p ∈ D, ∃ a, p.1 = EuclideanSpace.single a 1`) with $\lambda > 0$,
`ridgeClosedForm lam D` is the unique global minimizer of the ridge regression objective. -/
theorem isRidgeMinimizer_ridgeClosedForm {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {D : Multiset (EuclideanSpace ℝ (Fin d) × ℝ)}
    (honehot : ∀ p ∈ D, ∃ a : Fin d, p.1 = EuclideanSpace.single a 1) :
    IsRidgeMinimizer lam D (ridgeClosedForm lam D) ∧
      ∀ w' : EuclideanSpace ℝ (Fin d), IsRidgeMinimizer lam D w' → w' = ridgeClosedForm lam D := by
  let wstar := ridgeClosedForm lam D
  let N_a : Fin d → ℝ := fun a ↦ ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).card : ℝ)
  let T_a : Fin d → ℝ := fun a ↦ ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
    Prod.snd).sum
  have hwstar_coord : ∀ a : Fin d, wstar.ofLp a = T_a a / (N_a a + lam) := fun _ ↦ rfl
  have hsingle_inj : Function.Injective (fun a : Fin d ↦ (EuclideanSpace.single a (1 : ℝ) :
      EuclideanSpace ℝ (Fin d))) := fun a b h ↦ by
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp a) h
    simp only [PiLp.single_apply, ↓reduceIte] at hev
    by_contra hne
    rw [ite_eq_right hne] at hev
    norm_num at hev
  have hdiff_id : ∀ w' : EuclideanSpace ℝ (Fin d),
      ((1 / 2 : ℝ) * ((D.map fun p ↦ (@inner ℝ _ _ w' p.1 - p.2) ^ 2).sum) +
          (lam / 2) * ‖w'‖ ^ 2) -
        ((1 / 2 : ℝ) * ((D.map fun p ↦ (@inner ℝ _ _ wstar p.1 - p.2) ^ 2).sum) +
          (lam / 2) * ‖wstar‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ a : Fin d, (N_a a + lam) * (w'.ofLp a - wstar.ofLp a) ^ 2 := by
    intro w'
    have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ 2 = ∑ a : Fin d, (v.ofLp a) ^ 2 :=
      fun v ↦ by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
    have hdata_decomp : ∀ v : EuclideanSpace ℝ (Fin d),
        (D.map fun p ↦ (@inner ℝ _ _ v p.1 - p.2) ^ 2).sum =
          ∑ a : Fin d, ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
            fun p ↦ (v.ofLp a - p.2) ^ 2).sum := by
      intro v
      have hpart : D = (Finset.univ : Finset (Fin d)).val.bind
          fun a ↦ D.filter fun p ↦ p.1 = EuclideanSpace.single a 1 := by
        ext p
        rw [Multiset.count_bind]
        by_cases hp : p ∈ D
        · obtain ⟨a₀, ha₀⟩ := honehot p hp
          rw [Finset.sum_map_val, Finset.sum_eq_single a₀]
          · simp [ha₀]
          · intro a _ hne
            have hne_s : p.1 ≠ EuclideanSpace.single a 1 :=
              ha₀ ▸ fun h ↦ hne (hsingle_inj h).symm
            simp [hne_s]
          · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
        · have h0 : Multiset.count p D = 0 := Multiset.count_eq_zero.2 hp
          rw [h0, Finset.sum_map_val]
          symm
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [Multiset.count_eq_zero]
          simp [hp]
      conv_lhs => rw [hpart, Multiset.map_bind, Multiset.sum_bind, Finset.sum_map_val]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp ↦ ?_)
      have hpa := (Multiset.mem_filter.1 hp).2
      rw [hpa, EuclideanSpace.inner_single_right]
      simp
    rw [hdata_decomp w', hdata_decomp wstar, hnorm_sq w', hnorm_sq wstar]
    have hcoord_diff : ∀ a : Fin d,
        ((1 / 2 : ℝ) * ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
            fun p ↦ (w'.ofLp a - p.2) ^ 2).sum + (lam / 2) * (w'.ofLp a) ^ 2) -
          ((1 / 2 : ℝ) * ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
            fun p ↦ (wstar.ofLp a - p.2) ^ 2).sum + (lam / 2) * (wstar.ofLp a) ^ 2) =
        (1 / 2 : ℝ) * ((N_a a + lam) * (w'.ofLp a - wstar.ofLp a) ^ 2) := by
      intro a
      let Da := D.filter fun p ↦ p.1 = EuclideanSpace.single a 1
      have hlin : ∀ u : ℝ,
          (Da.map fun p ↦ (u - p.2) ^ 2).sum =
            N_a a * u ^ 2 - 2 * T_a a * u + (Da.map fun p ↦ p.2 ^ 2).sum := by
        intro u
        have h1 : (Da.map fun p ↦ (u - p.2) ^ 2) =
            Da.map (fun p ↦ (u ^ 2 + (-2 * u) * p.2) + p.2 ^ 2) :=
          Multiset.map_congr rfl fun p _ ↦ by ring
        rw [h1, Multiset.sum_map_add, Multiset.sum_map_add]
        have hconst : (Da.map (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ u ^ 2)).sum =
            N_a a * u ^ 2 := by
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        have hlin_term : (Da.map fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (-2 * u) * p.2).sum =
            (-2 * u) * T_a a := by
          have hmul : (Da.map fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (-2 * u) * p.2) =
              (Da.map Prod.snd).map ((-2 * u) * ·) := by
            rw [Multiset.map_map]; rfl
          rw [hmul, Multiset.sum_map_mul_left]
          simp only [Multiset.map_id']
          rfl
        rw [hconst, hlin_term]
        ring
      rw [hlin (w'.ofLp a), hlin (wstar.ofLp a)]
      have hnormal : (N_a a + lam) * wstar.ofLp a = T_a a := by
        rw [hwstar_coord a]
        have hpos : 0 < N_a a + lam := by
          have : 0 ≤ N_a a := Nat.cast_nonneg _
          linarith
        exact mul_div_cancel₀ _ hpos.ne'
      linear_combination (w'.ofLp a - wstar.ofLp a) * hnormal
    calc
      ((1 / 2 : ℝ) * (∑ a : Fin d, ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
          fun p ↦ (w'.ofLp a - p.2) ^ 2).sum) + (lam / 2) * ∑ a : Fin d, (w'.ofLp a) ^ 2) -
        ((1 / 2 : ℝ) * (∑ a : Fin d, ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
          fun p ↦ (wstar.ofLp a - p.2) ^ 2).sum) + (lam / 2) * ∑ a : Fin d, (wstar.ofLp a) ^ 2)
        = ∑ a : Fin d, (((1 / 2 : ℝ) * ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
            fun p ↦ (w'.ofLp a - p.2) ^ 2).sum + (lam / 2) * (w'.ofLp a) ^ 2) -
          ((1 / 2 : ℝ) * ((D.filter fun p ↦ p.1 = EuclideanSpace.single a 1).map
            fun p ↦ (wstar.ofLp a - p.2) ^ 2).sum + (lam / 2) * (wstar.ofLp a) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      _ = (1 / 2 : ℝ) * ∑ a : Fin d, (N_a a + lam) * (w'.ofLp a - wstar.ofLp a) ^ 2 := by
          simp_rw [hcoord_diff, ← Finset.mul_sum]
  refine ⟨fun w' ↦ ?_, fun w' hw' ↦ ?_⟩
  · have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin d, (N_a a + lam) * (w'.ofLp a - wstar.ofLp a) ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ ?_)
      have hpos : 0 ≤ N_a a + lam := by have : 0 ≤ N_a a := Nat.cast_nonneg _; linarith
      exact mul_nonneg hpos (sq_nonneg _)
    linarith [hdiff_id w']
  · have hle := hw' wstar
    have hdiff := hdiff_id w'
    have hsum_le : ∑ a : Fin d, (N_a a + lam) * (w'.ofLp a - wstar.ofLp a) ^ 2 ≤ 0 := by linarith
    have hsum_eq := le_antisymm hsum_le (Finset.sum_nonneg fun a _ ↦ by
      have hpos : 0 ≤ N_a a + lam := by have : 0 ≤ N_a a := Nat.cast_nonneg _; linarith
      exact mul_nonneg hpos (sq_nonneg _))
    ext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ by
      have hpos : 0 ≤ N_a a + lam := by have : 0 ≤ N_a a := Nat.cast_nonneg _; linarith
      exact mul_nonneg hpos (sq_nonneg _)).1 hsum_eq a (Finset.mem_univ a)
    have hpos : 0 < N_a a + lam := by have : 0 ≤ N_a a := Nat.cast_nonneg _; linarith
    rw [mul_eq_zero] at ha
    rcases ha with h0 | hsq
    · linarith
    · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- **Proposition 4.6 (`\label{prop:ridge-regression}`)**:
for $b \ge 1$, $d = 2b$, $n = 8b$, and ridge penalty $\lambda > 0$, there exist a distribution
$\mathcal{P}_S$ over one-hot datasets of size $n$ and singleton deletion requests
$U_1, \dots, U_b$ such that:
1. every sample in the support has size $n$ with `ridgeClosedForm lam (sampleOf ω)` minimizing
   the $\ell_2$-regularized ridge objective (`IsRidgeMinimizer`), and every deletion request
   $U_i(\omega) \le S(\omega)$ has size $1$;
2. every forget-only unlearning algorithm `(learn, unlearn)` over arbitrary measurable state space
   `W_mem` realizing `ridgeClosedForm lam` and satisfying $(\alpha, \varepsilon)$-Rényi
   unlearning at size $n$ up to singleton deletion budget $m = 1$ and empty-request utility $\eta$
   obeys
   $$I(M; S) \ge \frac{n}{8}\bigl(\log 3 - h(\beta_3) - \beta_3 \log 2\bigr);$$
3. on $\mathcal{P}_S$, the bare ridge-regression output $M_{\mathrm{bare}} =
   \mathcal{A}_{\mathrm{ridge}}(S)$ is identically zero, so $I(M_{\mathrm{bare}}; S) = 0$. -/
theorem ridgeRegression_memorization_lb {b : ℕ} (hb : 1 ≤ b) {lam : ℝ} (hlam : 0 < lam)
    {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    {W_mem : Type*} [MeasurableSpace W_mem]
    (proj : W_mem → EuclideanSpace ℝ (Fin (2 * b))) (hproj : Measurable proj)
    (learn : Multiset (EuclideanSpace ℝ (Fin (2 * b)) × ℝ) → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset (EuclideanSpace ℝ (Fin (2 * b)) × ℝ),
      (learn D).real (proj ⁻¹' {ridgeClosedForm lam D}) = 1)
    (unlearn : Multiset (EuclideanSpace ℝ (Fin (2 * b)) × ℝ) →
      Kernel W_mem (EuclideanSpace ℝ (Fin (2 * b))))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsStatefulRenyiUnlearningAtSize (8 * b) 1 α ε learn unlearn)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {w' | w' ≠ proj m_mem} ≤ η) :
    let d := 2 * b
    let n := 8 * b
    let blockOf : Fin b → Fin 3 → Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := fun j c ↦
      let cnt := c.val + 1
      let e_odd : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1
      let e_even : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1
      Multiset.replicate cnt (e_odd, 1) + Multiset.replicate cnt (e_odd, -1) +
        Multiset.replicate (4 - cnt) (e_even, 1) + Multiset.replicate (4 - cnt) (e_even, -1)
    let sampleOf : (Fin b → Fin 3) → Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := fun ω ↦
      (Finset.univ : Finset (Fin b)).val.bind fun j ↦ blockOf j (ω j)
    let reqOf : Fin b → (Fin b → Fin 3) → Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := fun i _ ↦
      {(EuclideanSpace.single ⟨2 * i.val, by omega⟩ 1, 1)}
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let β3 := clippedRecoveryError 3 barBeta
    let P := sampleModelMeasure sampleOf learn
    (0 < n ∧ ∀ ω : Fin b → Fin 3, (sampleOf ω).card = n) ∧
    (∀ (i : Fin b) (ω : Fin b → Fin 3), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card = 1) ∧
    (∀ ω : Fin b → Fin 3, IsRidgeMinimizer lam (sampleOf ω) (ridgeClosedForm lam (sampleOf ω))) ∧
    ((n : ℝ) / 8) * (Real.log 3 - Real.binEntropy β3 - β3 * Real.log 2) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal ∧
    (mutualInfoRV (fun z ↦ ridgeClosedForm lam (sampleOf z.1)) Prod.fst P).toReal = 0 := by
  intro d n blockOf sampleOf reqOf barBeta β3 P
  have hsingle_inj : Function.Injective (fun a : Fin d ↦ (EuclideanSpace.single a (1 : ℝ) :
      EuclideanSpace ℝ (Fin d))) := fun a b h ↦ by
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp a) h
    simp only [PiLp.single_apply, ↓reduceIte] at hev
    by_contra hne
    rw [ite_eq_right hne] at hev
    norm_num at hev
  have hcard : ∀ ω, (sampleOf ω).card = n := fun ω ↦ by
    dsimp only [sampleOf, n]
    rw [Multiset.card_bind, Finset.sum_map_val]
    have hblk : ∀ j : Fin b, (blockOf j (ω j)).card = 8 := fun j ↦ by
      dsimp only [blockOf]
      rw [Multiset.card_add, Multiset.card_add, Multiset.card_add,
        Multiset.card_replicate, Multiset.card_replicate,
        Multiset.card_replicate, Multiset.card_replicate]
      have := (ω j).isLt
      omega
    simp_rw [Function.comp_apply, hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    ring
  have hreq_le : ∀ i ω, reqOf i ω ≤ sampleOf ω := fun i ω ↦ by
    rw [Multiset.singleton_le]
    dsimp only [reqOf, sampleOf]
    rw [Multiset.mem_bind]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    dsimp only [blockOf]
    rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_add, Multiset.mem_replicate]
    exact Or.inl (Or.inl (Or.inl ⟨by omega, rfl⟩))
  have hreq_card : ∀ i ω, (reqOf i ω).card = 1 := fun i ω ↦ by simp [reqOf]
  have honehot : ∀ ω p, p ∈ sampleOf ω → ∃ a : Fin d, p.1 = EuclideanSpace.single a 1 := by
    intro ω p hp
    dsimp only [sampleOf] at hp
    rw [Multiset.mem_bind] at hp
    obtain ⟨j, _, hj⟩ := hp
    dsimp only [blockOf] at hj
    rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_replicate, Multiset.mem_replicate,
      Multiset.mem_replicate, Multiset.mem_replicate] at hj
    rcases hj with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact ⟨⟨2 * j.val, by omega⟩, rfl⟩
    · exact ⟨⟨2 * j.val, by omega⟩, rfl⟩
    · exact ⟨⟨2 * j.val + 1, by omega⟩, rfl⟩
    · exact ⟨⟨2 * j.val + 1, by omega⟩, rfl⟩
  have hfilter_even : ∀ (ω : Fin b → Fin 3) (j : Fin b),
      (sampleOf ω).filter (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1) =
        Multiset.replicate ((ω j).val + 1)
          (EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1, 1) +
        Multiset.replicate ((ω j).val + 1)
          (EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1, -1) := by
    intro ω j
    dsimp only [sampleOf]
    rw [Multiset.filter_bind]
    have hdisj : ∀ j' : Fin b, j' ≠ j →
        (blockOf j' (ω j')).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1) = 0 := by
      intro j' hne
      rw [Multiset.filter_eq_nil]
      intro p hp
      dsimp only [blockOf] at hp
      rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_add,
        Multiset.mem_replicate, Multiset.mem_replicate,
        Multiset.mem_replicate, Multiset.mem_replicate] at hp
      rcases hp with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
        · intro heq
          have hv := congrArg Fin.val (hsingle_inj heq)
          dsimp at hv; omega
    have hbind_single : ((Finset.univ : Finset (Fin b)).val.bind fun j' ↦
        (blockOf j' (ω j')).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1)) =
        (blockOf j (ω j)).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1) := by
      ext p
      rw [Multiset.count_bind, Finset.sum_map_val, Finset.sum_eq_single j]
      · intro j' _ hne; rw [hdisj j' hne, Multiset.count_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hbind_single]
    dsimp only [blockOf]
    rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    have hne_pair : ¬ ((EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1) := by
      intro heq; have hv := congrArg Fin.val (hsingle_inj heq); dsimp at hv; omega
    simp [hne_pair]
  have hfilter_odd : ∀ (ω : Fin b → Fin 3) (j : Fin b),
      (sampleOf ω).filter (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1) =
        Multiset.replicate (4 - ((ω j).val + 1))
          (EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1, 1) +
        Multiset.replicate (4 - ((ω j).val + 1))
          (EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1, -1) := by
    intro ω j
    dsimp only [sampleOf]
    rw [Multiset.filter_bind]
    have hdisj : ∀ j' : Fin b, j' ≠ j →
        (blockOf j' (ω j')).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1) = 0 := by
      intro j' hne
      rw [Multiset.filter_eq_nil]
      intro p hp
      dsimp only [blockOf] at hp
      rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_add,
        Multiset.mem_replicate, Multiset.mem_replicate,
        Multiset.mem_replicate, Multiset.mem_replicate] at hp
      rcases hp with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
        · intro heq
          have hv := congrArg Fin.val (hsingle_inj heq)
          dsimp at hv; omega
    have hbind_single : ((Finset.univ : Finset (Fin b)).val.bind fun j' ↦
        (blockOf j' (ω j')).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1)) =
        (blockOf j (ω j)).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1) := by
      ext p
      rw [Multiset.count_bind, Finset.sum_map_val, Finset.sum_eq_single j]
      · intro j' _ hne; rw [hdisj j' hne, Multiset.count_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [hbind_single]
    dsimp only [blockOf]
    rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      filter_replicate_eq, filter_replicate_eq, filter_replicate_eq, filter_replicate_eq]
    have hne_pair : ¬ ((EuclideanSpace.single ⟨2 * j.val, by omega⟩ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1) := by
      intro heq; have hv := congrArg Fin.val (hsingle_inj heq); dsimp at hv; omega
    simp [hne_pair]
  have hW_full : ∀ ω, ridgeClosedForm lam (sampleOf ω) = 0 := by
    intro ω
    ext a
    simp only [ridgeClosedForm, WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.zero_apply]
    have ha_lt : a.val < 2 * b := a.isLt
    rcases Nat.even_or_odd a.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_lt : 2 * k < d := by dsimp only [d]; omega
      have ha_eq : a = ⟨2 * k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_eq, hfilter_even ω ⟨k, by omega⟩]
      simp [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
    · have hk_lt : 2 * k + 1 < d := by dsimp only [d]; omega
      have ha_eq : a = ⟨2 * k + 1, hk_lt⟩ := Fin.ext (by dsimp only; omega)
      rw [ha_eq, hfilter_odd ω ⟨k, by omega⟩]
      simp [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
  let targetVec : Fin b → Fin 3 → EuclideanSpace ℝ (Fin d) := fun i c ↦
    (-1 / ((2 * (c.val + 1) - 1 : ℕ) + lam)) •
      EuclideanSpace.single ⟨2 * i.val, by omega⟩ 1
  have htarget_inj : ∀ i : Fin b, Function.Injective (targetVec i) := fun i c₁ c₂ h ↦ by
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦
      v.ofLp ⟨2 * i.val, by omega⟩) h
    dsimp only [targetVec] at hev
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hev
    have hp1 : (0 : ℝ) < ((2 * (c₁.val + 1) - 1 : ℕ) : ℝ) + lam := by
      have : (0 : ℝ) ≤ ((2 * (c₁.val + 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hp2 : (0 : ℝ) < ((2 * (c₂.val + 1) - 1 : ℕ) : ℝ) + lam := by
      have : (0 : ℝ) ≤ ((2 * (c₂.val + 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    rw [div_eq_div_iff hp1.ne' hp2.ne'] at hev
    have hcast : ((2 * (c₁.val + 1) - 1 : ℕ) : ℝ) = ((2 * (c₂.val + 1) - 1 : ℕ) : ℝ) := by
      linarith
    have hnat : 2 * (c₁.val + 1) - 1 = 2 * (c₂.val + 1) - 1 := by exact_mod_cast hcast
    ext; omega
  have hW_ret : ∀ (i : Fin b) (ω : Fin b → Fin 3),
      ridgeClosedForm lam (retainedDataset (sampleOf ω) (reqOf i ω)) =
        targetVec i (ω i) := by
    intro i ω
    ext a
    simp only [ridgeClosedForm, WithLp.equiv_symm_apply, PiLp.toLp_apply, targetVec,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    have hfilter_sub : (retainedDataset (sampleOf ω) (reqOf i ω)).filter
        (fun p ↦ p.1 = EuclideanSpace.single a 1) =
        ((sampleOf ω).filter (fun p ↦ p.1 = EuclideanSpace.single a 1)) -
        ((reqOf i ω).filter (fun p ↦ p.1 = EuclideanSpace.single a 1)) := by
      rw [retainedDataset_eq_sub, Multiset.filter_sub]
    rw [hfilter_sub]
    by_cases hai : a = ⟨2 * i.val, by omega⟩
    · rw [hai, ite_eq_left rfl, mul_one, hfilter_even ω i]
      have hreq_f : (reqOf i ω).filter
          (fun p ↦ p.1 = EuclideanSpace.single ⟨2 * i.val, by omega⟩ 1) =
          {(EuclideanSpace.single ⟨2 * i.val, by omega⟩ 1, 1)} := by
        dsimp only [reqOf]
        rw [Multiset.filter_singleton, ite_eq_left rfl]
      rw [hreq_f]
      let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2 * i.val, by omega⟩ 1
      have hsub_eq : (Multiset.replicate ((ω i).val + 1) (e_i, (1 : ℝ)) +
          Multiset.replicate ((ω i).val + 1) (e_i, (-1 : ℝ))) - {(e_i, (1 : ℝ))} =
          Multiset.replicate (ω i).val (e_i, (1 : ℝ)) +
          Multiset.replicate ((ω i).val + 1) (e_i, (-1 : ℝ)) := by
        rw [add_comm ((ω i).val) 1, Multiset.replicate_add, Multiset.replicate_one,
          add_assoc, add_comm ({(e_i, (1 : ℝ))} : Multiset _)]
        rw [add_tsub_cancel_right, add_comm 1 ((ω i).val)]
      change (Multiset.map Prod.snd
        ((Multiset.replicate ((ω i).val + 1) (e_i, (1 : ℝ)) +
          Multiset.replicate ((ω i).val + 1) (e_i, (-1 : ℝ))) - {(e_i, (1 : ℝ))})).sum /
        (((Multiset.replicate ((ω i).val + 1) (e_i, (1 : ℝ)) +
          Multiset.replicate ((ω i).val + 1) (e_i, (-1 : ℝ))) - {(e_i, (1 : ℝ))}).card + lam) = _
      rw [hsub_eq]
      simp only [Multiset.card_add, Multiset.card_replicate, Multiset.map_add, Multiset.sum_add,
        Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, mul_one, mul_neg]
      have hcard_cast : (((ω i).val + ((ω i).val + 1) : ℕ) : ℝ) =
          ((2 * ((ω i).val + 1) - 1 : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcard_cast]
      congr 1
      push_cast; ring
    · rw [ite_eq_right hai, mul_zero]
      have hreq_f : (reqOf i ω).filter (fun p ↦ p.1 = EuclideanSpace.single a 1) = 0 := by
        dsimp only [reqOf]
        rw [Multiset.filter_singleton, ite_eq_right (fun h ↦ hai (hsingle_inj h).symm)]
        rfl
      rw [hreq_f, Multiset.sub_zero]
      have ha_lt : a.val < 2 * b := a.isLt
      rcases Nat.even_or_odd a.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_lt : 2 * k < d := by dsimp only [d]; omega
        have ha_eq : a = ⟨2 * k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [ha_eq, hfilter_even ω ⟨k, by omega⟩]
        simp [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
      · have hk_lt : 2 * k + 1 < d := by dsimp only [d]; omega
        have ha_eq : a = ⟨2 * k + 1, hk_lt⟩ := Fin.ext (by dsimp only; omega)
        rw [ha_eq, hfilter_odd ω ⟨k, by omega⟩]
        simp [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
  refine ⟨⟨by dsimp only [n]; omega, hcard⟩, fun i ω ↦ ⟨hreq_le i ω, hreq_card i ω⟩,
    fun ω ↦ (isRidgeMinimizer_ridgeClosedForm hlam (honehot ω)).1, ?_, ?_⟩
  · let cand : ∀ i : Fin b,
        ((Fin i.val → EuclideanSpace ℝ (Fin d)) ×
          (Fin (i.val + 1) →
            {u : Multiset (EuclideanSpace ℝ (Fin d) × ℝ) // ∃ k ω, reqOf k ω = u})) →
        Fin 3 → EuclideanSpace ℝ (Fin d) :=
      fun i _ c ↦ targetVec i c
    have hlb := markov_conditional_support_lb_of_uniform hα hε sampleOf hcard
      (ridgeClosedForm lam) reqOf hreq_le (fun i ω ↦ (hreq_card i ω).le)
      proj hproj learn htrain_proj unlearn hru hη0 hutil
      (fun _ ↦ 3) (fun _ ↦ by omega) cand
      (fun i ω ↦ ⟨ω i, by rw [hW_ret]⟩)
    have hent_step : ∀ i : Fin b,
        condEntropyRVReal (collapsedTargetVal sampleOf reqOf (ridgeClosedForm lam) i)
          (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin b))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (ridgeClosedForm lam) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin b))
              (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype (Fin b → Fin 3)).toMeasure = Real.log 3 := by
      intro i
      let embedFin_i : Fin 3 → CollapsedTarget sampleOf reqOf (ridgeClosedForm lam) :=
        fun c ↦ collapseTarget sampleOf reqOf (ridgeClosedForm lam) (targetVec i c)
      have hembedFin_inj : Function.Injective embedFin_i :=
        collapseTarget_comp_injective sampleOf reqOf (ridgeClosedForm lam) (htarget_inj i)
          fun c ↦ ⟨i, fun j ↦ if j = i then c else 0, by rw [hW_ret]; simp⟩
      let g_i : ({j : Fin b // j ≠ i} → Fin 3) →
          ((Fin i.val → CollapsedTarget sampleOf reqOf (ridgeClosedForm lam)) ×
            (Fin (i.val + 1) → CollapsedRequest reqOf)) :=
        fun ω_other ↦
          (fun k : Fin i.val ↦
            let idx_k : {j : Fin b // j ≠ i} := ⟨⟨k.val, k.isLt.trans i.isLt⟩, by
              intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
            collapseTarget sampleOf reqOf (ridgeClosedForm lam)
              (targetVec ⟨k.val, k.isLt.trans i.isLt⟩ (ω_other idx_k)),
           fun k : Fin (i.val + 1) ↦
            CollapsedRequest.val
              {(EuclideanSpace.single ⟨2 * (⟨k.val, Nat.lt_of_lt_of_le k.isLt
                (Nat.succ_le_of_lt i.isLt)⟩ : Fin b).val, by omega⟩ 1, 1)}
              ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩,
               fun _ ↦ ⟨0, by decide⟩, rfl⟩)
      have hW_eq : collapsedTargetVal sampleOf reqOf (ridgeClosedForm lam) i =
          fun ω ↦ embedFin_i (ω i) := by
        funext ω
        rw [← collapseTarget_target sampleOf reqOf (ridgeClosedForm lam) i ω, hW_ret]
      have hH_eq : (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin b))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (ridgeClosedForm lam) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin b))
              (fun k ↦ collapsedRequestVal reqOf k ω) i)) =
          fun ω ↦ g_i (fun j : {j : Fin b // j ≠ i} ↦ ω j.1) := by
        funext ω
        ext1
        · ext k
          simp only [strictPrefixTuple_apply, Equiv.refl_apply, g_i]
          rw [← collapseTarget_target sampleOf reqOf (ridgeClosedForm lam), hW_ret]
        · ext k
          simp only [inclusivePrefixTuple_apply, Equiv.refl_apply, g_i]
          rfl
      rw [hW_eq, hH_eq]
      exact condEntropyRVReal_uniform_coord_of_factor (by decide : 2 ≤ 3) i
        embedFin_i hembedFin_inj g_i
    simp_rw [hent_step, ite_eq_left (by decide : 2 ≤ 3), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hlb
    have hb_eq : (b : ℝ) = (n : ℝ) / 8 := by
      dsimp only [n]; push_cast; ring
    rw [← hb_eq]
    convert hlb using 2
    simp only [fanoPenalty_def, β3]
    norm_num; ring
  · exact (bare_mutualInfo_eq_zero_of_const sampleOf learn (ridgeClosedForm lam) hW_full).2

/-- **Bare deterministic-learner corollary of Proposition 4.6 (`\label{prop:ridge-regression}`)**:
specialization of `ridgeRegression_memorization_lb` to `learn = deterministicLearner
(ridgeClosedForm lam)`, `W_mem = EuclideanSpace ℝ (Fin (2 * b))`, and `proj = id`. -/
theorem ridgeRegression_memorization_lb_deterministic {b : ℕ} (hb : 1 ≤ b) {lam : ℝ}
    (hlam : 0 < lam) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (unlearn : Multiset (EuclideanSpace ℝ (Fin (2 * b)) × ℝ) →
      Kernel (EuclideanSpace ℝ (Fin (2 * b))) (EuclideanSpace ℝ (Fin (2 * b))))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize (8 * b) 1 α ε
      (deterministicLearner (ridgeClosedForm lam)) unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn) :
    let d := 2 * b
    let n := 8 * b
    let blockOf : Fin b → Fin 3 → Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := fun j c ↦
      let cnt := c.val + 1
      let e_odd : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2 * j.val, by omega⟩ 1
      let e_even : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨2 * j.val + 1, by omega⟩ 1
      Multiset.replicate cnt (e_odd, 1) + Multiset.replicate cnt (e_odd, -1) +
        Multiset.replicate (4 - cnt) (e_even, 1) + Multiset.replicate (4 - cnt) (e_even, -1)
    let sampleOf : (Fin b → Fin 3) → Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := fun ω ↦
      (Finset.univ : Finset (Fin b)).val.bind fun j ↦ blockOf j (ω j)
    let reqOf : Fin b → (Fin b → Fin 3) → Multiset (EuclideanSpace ℝ (Fin d) × ℝ) := fun i _ ↦
      {(EuclideanSpace.single ⟨2 * i.val, by omega⟩ 1, 1)}
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let β3 := clippedRecoveryError 3 barBeta
    let P := sampleModelMeasure sampleOf (deterministicLearner (ridgeClosedForm lam))
    (0 < n ∧ ∀ ω : Fin b → Fin 3, (sampleOf ω).card = n) ∧
    (∀ (i : Fin b) (ω : Fin b → Fin 3), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card = 1) ∧
    (∀ ω : Fin b → Fin 3, IsRidgeMinimizer lam (sampleOf ω) (ridgeClosedForm lam (sampleOf ω))) ∧
    ((n : ℝ) / 8) * (Real.log 3 - Real.binEntropy β3 - β3 * Real.log 2) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal ∧
    (mutualInfoRV (fun z ↦ ridgeClosedForm lam (sampleOf z.1)) Prod.fst P).toReal = 0 := by
  rw [hasDiscreteEmptyRequestUtility_iff] at hutil
  exact ridgeRegression_memorization_lb hb hlam hα hε hutil.1
    id measurable_id (deterministicLearner (ridgeClosedForm lam)) (fun D ↦ by
      rw [deterministicLearner_apply, Measure.real, Set.preimage_id,
        Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton _),
        Pi.one_apply, ENNReal.toReal_one])
    unlearn (isStatefulRenyiUnlearningAtSize_iff.2 fun S hS U hUS hUm ↦
      isRenyiUnlearningAtSize_iff.1 hru S hS U hUS hUm)
    (fun w ↦ hutil.2.2 w)

end RidgeRegression

end Papers.arxiv_2610_10519
