module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.VariationalBayes

/-!
# Markov Blankets and Active Inference Free Energy Functionals

Formalization of Section 3.3.2 (`3-bays/3_bays.tex`) of `arXiv:2605.12536v1`:

1. **Markov Blankets (`Section 3.3.2.1`)**:
   partitioned tuple `MarkovBlanketState` $(\eta, \omega, \alpha, \bm{x})$, conditional independence
   `IsMarkovBlanketCondIndep` (`isMarkovBlanketCondIndep_cond_eq`), and non-degenerate witness
   `exists_isMarkovBlanketCondIndep`.
2. **Discrete POMDP Generative Model (`Section 3.3.2.1`, Eq. 3.11)**:
   `pomdpGenerativeModel`, prefix marginal `pomdpPrefixMarginal`, future-observation marginalization
   (`sum_pomdpGenerativeModel_eq_pomdpPrefixMarginal`), and normalization
   `isProbDist_pomdpGenerativeModel`.
3. **Path-Space Active Inference Functionals (`Section 3.3.2.2`)**:
   `activeInferenceVFE` (generalized for arbitrary `q_post` vs `q_int`), `activeInferenceEFE`
   and fixed-observation evidence identity `activeInferenceEFE_fixed_obs_eq_neg_log`,
   `generalizedFreeEnergy` (distinguishing `q_cond` and `q_subj`), and the shared minimizer
   theorem `generalizedFreeEnergy_shared_minimizer`.
4. **Discrete POMDP VFE, EFE, and Softmax Policies (`Section 3.3.2.2`)**:
   `discretePomdpVFE` and `discretePomdpVFE_eq_posteriorKL_sub_logEvidence` tied to
   `pomdpPrefixMarginal`, literal `discretePomdpEFELiteral` (`3_bays.tex:602, 605-611`), repaired
   `discretePomdpEFE` using `pomdpGenerativeModel`'s observation likelihood factor, and
   `softmaxPolicyPosterior`.

## Main declarations

- `Papers.arxiv_2605_12536.MarkovBlanketState`,
  `Papers.arxiv_2605_12536.IsMarkovBlanketCondIndep`,
  `Papers.arxiv_2605_12536.exists_isMarkovBlanketCondIndep`,
  `Papers.arxiv_2605_12536.pomdpGenerativeModel`,
  `Papers.arxiv_2605_12536.pomdpPrefixMarginal`,
  `Papers.arxiv_2605_12536.sum_pomdpGenerativeModel_eq_pomdpPrefixMarginal`,
  `Papers.arxiv_2605_12536.isProbDist_pomdpGenerativeModel`.
- `Papers.arxiv_2605_12536.activeInferenceVFE`,
  `Papers.arxiv_2605_12536.activeInferenceVFE_eq_discreteKLDiv_sub_log`,
  `Papers.arxiv_2605_12536.activeInferenceEFE`,
  `Papers.arxiv_2605_12536.activeInferenceEFE_fixed_obs_eq_neg_log`,
  `Papers.arxiv_2605_12536.generalizedFreeEnergy`,
  `Papers.arxiv_2605_12536.generalizedFreeEnergy_shared_minimizer`.
- `Papers.arxiv_2605_12536.discretePomdpVFE`,
  `Papers.arxiv_2605_12536.discretePomdpVFE_eq_posteriorKL_sub_logEvidence`,
  `Papers.arxiv_2605_12536.discretePomdpEFELiteral`,
  `Papers.arxiv_2605_12536.discretePomdpEFE`,
  `Papers.arxiv_2605_12536.discretePomdpEFE_eq_energy_sub_entropy`,
  `Papers.arxiv_2605_12536.softmaxPolicyPosterior`.

## Source correspondence

Corresponds to Section 3.3.2 (`3-bays/3_bays.tex:355-641`) of `arXiv:2605.12536v1`. See
`Papers/arxiv_2605_12536/README.md`
(`## Formalization Notes`) and `Papers/arxiv_2605_12536/Errata.lean` for discrepancies at
`3_bays.tex:487-515` and `3_bays.tex:602, 605-611`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section ActiveInference

/-- Partitioned Markov blanket system state $\bm{S}^t = (\eta^t, \omega^t, \alpha^t, \bm{x}^t)$
consisting of external states $\eta$, sensory states $\omega$, active states $\alpha$, and
internal states $\bm{x}$ (Section 3.3.2.1). -/
structure MarkovBlanketState (E O A I : Type*) where
  /-- External environmental state $\eta$. -/
  ext : E
  /-- Sensory blanket state $\omega$. -/
  sens : O
  /-- Active blanket state $\alpha$. -/
  act : A
  /-- Internal cognitive state $\bm{x}$. -/
  int : I

/-- Finite type instance for `MarkovBlanketState` induced by finite component types. -/
instance instFintypeMarkovBlanketState {E O A I : Type*}
    [Fintype E] [Fintype O] [Fintype A] [Fintype I] :
    Fintype (MarkovBlanketState E O A I) :=
  Fintype.ofEquiv (E × O × A × I)
    { toFun := fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun s ↦ (s.ext, s.sens, s.act, s.int)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- Markov blanket conditional independence between external states $E$ and internal states $I$
given blanket states $(\omega, \alpha)$ for a joint distribution $p$ on $(E, O, A, I)$:
$$p(\eta, \omega, \alpha, \bm{x}) p_B(\omega, \alpha) =
p_{E,B}(\eta, \omega, \alpha) p_{I,B}(\bm{x}, \omega, \alpha).$$ -/
def IsMarkovBlanketCondIndep {E O A I : Type*} [Fintype E] [Fintype I]
    (p : MarkovBlanketState E O A I → ℝ) : Prop :=
  ∀ (η : E) (ω : O) (α : A) (x : I),
    p ⟨η, ω, α, x⟩ * (∑ η' : E, ∑ x' : I, p ⟨η', ω, α, x'⟩) =
      (∑ x' : I, p ⟨η, ω, α, x'⟩) * (∑ η' : E, p ⟨η', ω, α, x⟩)

/-- Ratio-factorization form of Markov blanket conditional independence:
$p(\eta, \bm{x} \mid \omega, \alpha) = p(\eta \mid \omega, \alpha) p(\bm{x} \mid \omega, \alpha)$
whenever the blanket marginal $p_B(\omega, \alpha) \ne 0$ (Section 3.3.2.1, Eq. 3.10). -/
theorem isMarkovBlanketCondIndep_cond_eq {E O A I : Type*} [Fintype E] [Fintype I]
    {p : MarkovBlanketState E O A I → ℝ} (hind : IsMarkovBlanketCondIndep p)
    {ω : O} {α : A} (hblanket : (∑ η' : E, ∑ x' : I, p ⟨η', ω, α, x'⟩) ≠ 0)
    (η : E) (x : I) :
    p ⟨η, ω, α, x⟩ / (∑ η' : E, ∑ x' : I, p ⟨η', ω, α, x'⟩) =
      ((∑ x' : I, p ⟨η, ω, α, x'⟩) / (∑ η' : E, ∑ x' : I, p ⟨η', ω, α, x'⟩)) *
        ((∑ η' : E, p ⟨η', ω, α, x⟩) / (∑ η' : E, ∑ x' : I, p ⟨η', ω, α, x'⟩)) := by
  have h := hind η ω α x
  field_simp [hblanket]
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness for `IsMarkovBlanketCondIndep` on
binary Markov-blanket states, constructed as a strictly positive non-uniform product
distribution. -/
theorem exists_isMarkovBlanketCondIndep :
    ∃ p : MarkovBlanketState Bool Bool Bool Bool → ℝ,
      IsProbDist p ∧ IsMarkovBlanketCondIndep p ∧
        p ⟨true, true, true, true⟩ ≠ p ⟨false, true, true, true⟩ := by
  let pExt : Bool → ℝ := fun b ↦ if b then (1 : ℝ) / 4 else 3 / 4
  let pSens : Bool → ℝ := fun b ↦ if b then (1 : ℝ) / 3 else 2 / 3
  let pAct : Bool → ℝ := fun b ↦ if b then (2 : ℝ) / 5 else 3 / 5
  let pInt : Bool → ℝ := fun b ↦ if b then (1 : ℝ) / 5 else 4 / 5
  let p : MarkovBlanketState Bool Bool Bool Bool → ℝ := fun s ↦
    pExt s.ext * pSens s.sens * pAct s.act * pInt s.int
  have hExt_nonneg : ∀ b, 0 ≤ pExt b := fun b ↦ by cases b <;> norm_num [pExt]
  have hSens_nonneg : ∀ b, 0 ≤ pSens b := fun b ↦ by cases b <;> norm_num [pSens]
  have hAct_nonneg : ∀ b, 0 ≤ pAct b := fun b ↦ by cases b <;> norm_num [pAct]
  have hInt_nonneg : ∀ b, 0 ≤ pInt b := fun b ↦ by cases b <;> norm_num [pInt]
  have hExt_sum : (∑ b : Bool, pExt b) = 1 := by norm_num [pExt, Fintype.sum_bool]
  have hSens_sum : (∑ b : Bool, pSens b) = 1 := by norm_num [pSens, Fintype.sum_bool]
  have hAct_sum : (∑ b : Bool, pAct b) = 1 := by norm_num [pAct, Fintype.sum_bool]
  have hInt_sum : (∑ b : Bool, pInt b) = 1 := by norm_num [pInt, Fintype.sum_bool]
  have hp : ∀ η ω α x : Bool, p ⟨η, ω, α, x⟩ = pExt η * pSens ω * pAct α * pInt x :=
    fun _ _ _ _ ↦ rfl
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun s ↦ mul_nonneg (mul_nonneg (mul_nonneg (hExt_nonneg s.ext) (hSens_nonneg s.sens))
      (hAct_nonneg s.act)) (hInt_nonneg s.int), ?_⟩
    let e : MarkovBlanketState Bool Bool Bool Bool ≃ Bool × Bool × Bool × Bool :=
      { toFun := fun s ↦ (s.ext, s.sens, s.act, s.int)
        invFun := fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk]
    simp_rw [hp, ← Finset.mul_sum, hInt_sum, mul_one]
    simp_rw [← Finset.mul_sum, hAct_sum, mul_one]
    simp_rw [← Finset.mul_sum, hSens_sum, mul_one, hExt_sum]
  · intro η ω α x
    have hsum_int : ∀ η' : Bool,
        (∑ x' : Bool, p ⟨η', ω, α, x'⟩) = pExt η' * pSens ω * pAct α := fun η' ↦ by
      simp_rw [hp, ← Finset.mul_sum, hInt_sum, mul_one]
    have hsum_ext : (∑ η' : Bool, p ⟨η', ω, α, x⟩) = pSens ω * pAct α * pInt x := by
      simp_rw [hp, mul_assoc, ← Finset.sum_mul, hExt_sum, one_mul]
    have hsum_both : (∑ η' : Bool, ∑ x' : Bool, p ⟨η', ω, α, x'⟩) = pSens ω * pAct α := by
      simp_rw [hsum_int, ← Finset.sum_mul, hExt_sum, one_mul]
    rw [hsum_both, hsum_int η, hsum_ext, hp]
    ring
  · norm_num [p, pExt, pSens, pAct, pInt]

/-- Discrete POMDP active inference generative model
$$\mathbb{P}(\omega^{0:T}, \eta^{0:T}, A, \alpha^{0:T}) =
\mathbb{P}(\alpha^{0:T}) \mathbb{P}(A) \mathbb{P}(\eta^0)
\prod_{t=1}^T \mathbb{P}(\eta^t \mid \eta^{t-1}, \alpha^{0:T})
\prod_{t=0}^T \mathbb{P}(\omega^t \mid \eta^t, A)$$
(Section 3.3.2.1, Eq. 3.11, `\cite{daCosta20}`). -/
def pomdpGenerativeModel {Ω_obs Ω_ext Θ Ω_act : Type*} (T : ℕ)
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs) (η : Fin (T + 1) → Ω_ext)
    (A : Θ) (α : Fin (T + 1) → Ω_act) : ℝ :=
  pAlpha α * pA A * pEta0 (η 0) *
    (∏ t : Fin T, pTrans (η t.castSucc) α (η t.succ)) *
    (∏ t : Fin (T + 1), pObs (η t) A (ω t))

/-- Unfolding lemma for `pomdpGenerativeModel`. -/
lemma pomdpGenerativeModel_def {Ω_obs Ω_ext Θ Ω_act : Type*} (T : ℕ)
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs) (η : Fin (T + 1) → Ω_ext)
    (A : Θ) (α : Fin (T + 1) → Ω_act) :
    pomdpGenerativeModel T pAlpha pA pEta0 pTrans pObs ω η A α =
      pAlpha α * pA A * pEta0 (η 0) *
        (∏ t : Fin T, pTrans (η t.castSucc) α (η t.succ)) *
        (∏ t : Fin (T + 1), pObs (η t) A (ω t)) := by rfl

/-- Marginal prefix joint probability $\mathbb{P}(\omega^{0:t}, \eta^{0:T}, A, \alpha^{0:T})$
obtained by integrating out future observations $\omega^{t+1:T}$ (`3_bays.tex:574-582`). -/
def pomdpPrefixMarginal {Ω_obs Ω_ext Θ Ω_act : Type*} (T : ℕ) (t : Fin (T + 1))
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs) (η : Fin (T + 1) → Ω_ext)
    (A : Θ) (α : Fin (T + 1) → Ω_act) : ℝ :=
  pAlpha α * pA A * pEta0 (η 0) *
    (∏ s : Fin T, pTrans (η s.castSucc) α (η s.succ)) *
    (∏ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ s ≤ t), pObs (η s) A (ω s))

/-- At the terminal horizon `t = Fin.last T`, `pomdpPrefixMarginal` coincides with
`pomdpGenerativeModel`. -/
lemma pomdpPrefixMarginal_last {Ω_obs Ω_ext Θ Ω_act : Type*} (T : ℕ)
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs) (η : Fin (T + 1) → Ω_ext)
    (A : Θ) (α : Fin (T + 1) → Ω_act) :
    pomdpPrefixMarginal T (Fin.last T) pAlpha pA pEta0 pTrans pObs ω η A α =
      pomdpGenerativeModel T pAlpha pA pEta0 pTrans pObs ω η A α := by
  simp [pomdpPrefixMarginal, pomdpGenerativeModel, Fin.le_last]

/-- Marginalizing future observations $\omega^{s}$ for $s > t$ out of `pomdpGenerativeModel`
recovers `pomdpPrefixMarginal` (`3_bays.tex:574-582`). -/
theorem sum_pomdpGenerativeModel_eq_pomdpPrefixMarginal {Ω_obs Ω_ext Θ Ω_act : Type*}
    [Fintype Ω_obs] [DecidableEq Ω_obs] (T : ℕ) (t : Fin (T + 1))
    {pAlpha : (Fin (T + 1) → Ω_act) → ℝ} {pA : Θ → ℝ} {pEta0 : Ω_ext → ℝ}
    {pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ} {pObs : Ω_ext → Θ → Ω_obs → ℝ}
    (hpObs : ∀ e A, IsProbDist (pObs e A))
    (ω : Fin (T + 1) → Ω_obs) (η : Fin (T + 1) → Ω_ext)
    (A : Θ) (α : Fin (T + 1) → Ω_act) :
    (∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (T + 1) → Ω_obs ↦ ∀ s ≤ t, ω' s = ω s),
        pomdpGenerativeModel T pAlpha pA pEta0 pTrans pObs ω' η A α) =
      pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω η A α := by
  let P : Finset (Fin (T + 1)) := Finset.univ.filter (fun s : Fin (T + 1) ↦ s ≤ t)
  let c : ℝ := pAlpha α * pA A * pEta0 (η 0) *
    (∏ s : Fin T, pTrans (η s.castSucc) α (η s.succ)) *
    (∏ s ∈ P, pObs (η s) A (ω s))
  have hterm :
      ∀ ω' ∈ Finset.univ.filter (fun ω' : Fin (T + 1) → Ω_obs ↦ ∀ s ≤ t, ω' s = ω s),
        pomdpGenerativeModel T pAlpha pA pEta0 pTrans pObs ω' η A α =
          c * ∏ s ∈ Pᶜ, pObs (η s) A (ω' s) := fun ω' hω' ↦ by
    have hmatch := (Finset.mem_filter.mp hω').2
    rw [pomdpGenerativeModel_def, ← Finset.prod_mul_prod_compl P (fun s ↦ pObs (η s) A (ω' s))]
    have hpref : (∏ s ∈ P, pObs (η s) A (ω' s)) = ∏ s ∈ P, pObs (η s) A (ω s) :=
      Finset.prod_congr rfl fun s hs ↦ congrArg _ (hmatch s (Finset.mem_filter.mp hs).2)
    rw [hpref]; dsimp [c]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  let φ : (↥Pᶜ → Ω_obs) → (Fin (T + 1) → Ω_obs) := fun g s ↦
    if h : s ∈ Pᶜ then g ⟨s, h⟩ else ω s
  have hsum_fut : (∑ ω' ∈ Finset.univ.filter
      (fun ω' : Fin (T + 1) → Ω_obs ↦ ∀ s ≤ t, ω' s = ω s),
      ∏ s ∈ Pᶜ, pObs (η s) A (ω' s)) = 1 := by
    have hbij : (∑ g : ↥Pᶜ → Ω_obs, ∏ s : ↥Pᶜ, pObs (η s.1) A (g s)) =
        ∑ ω' ∈ Finset.univ.filter
          (fun ω' : Fin (T + 1) → Ω_obs ↦ ∀ s ≤ t, ω' s = ω s),
          ∏ s ∈ Pᶜ, pObs (η s) A (ω' s) := by
      refine Finset.sum_bij (fun g _ ↦ φ g) (fun g _ ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_)
        (fun ω' hω' ↦ ?_) (fun g _ ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs ↦ ?_⟩
        have hnot : s ∉ Pᶜ := by simp [P, hs]
        exact dite_eq_right (fun h ↦ absurd h hnot)
      · funext s
        have h1 := congrFun h s.1
        change (if h : s.1 ∈ Pᶜ then g₁ ⟨s.1, h⟩ else ω s.1) =
          (if h : s.1 ∈ Pᶜ then g₂ ⟨s.1, h⟩ else ω s.1) at h1
        rw [dite_eq_left s.2, dite_eq_left s.2] at h1
        exact h1
      · refine ⟨fun s ↦ ω' s.1, Finset.mem_univ _, ?_⟩
        funext s
        by_cases hs : s ∈ Pᶜ
        · exact dite_eq_left hs
        · have hsle : s ≤ t := by simpa [P] using hs
          exact (dite_eq_right (fun h ↦ absurd h hs)).trans
            ((Finset.mem_filter.mp hω').2 s hsle).symm
      · rw [← Finset.prod_coe_sort Pᶜ (fun s ↦ pObs (η s) A (φ g s))]
        refine Finset.prod_congr rfl fun s _ ↦ congrArg (pObs (η s.1) A) ?_
        change g s = if h : s.1 ∈ Pᶜ then g ⟨s.1, h⟩ else ω s.1
        rw [dite_eq_left s.2]
    rw [← hbij, ← Fintype.prod_sum (fun s : ↥Pᶜ ↦ fun o : Ω_obs ↦ pObs (η s.1) A o)]
    exact Finset.prod_eq_one fun s _ ↦ (hpObs (η s.1) A).sum_eq_one
  rw [hsum_fut, mul_one]; rfl

private lemma sum_markovEta_eq_one {Ω_ext : Type*} [Fintype Ω_ext] (T : ℕ)
    {pEta0 : Ω_ext → ℝ} {K : Ω_ext → Ω_ext → ℝ}
    (h0 : ∑ e : Ω_ext, pEta0 e = 1) (hK : ∀ e : Ω_ext, ∑ e' : Ω_ext, K e e' = 1) :
    (∑ η : Fin (T + 1) → Ω_ext, pEta0 (η 0) * ∏ t : Fin T, K (η t.castSucc) (η t.succ)) = 1 := by
  induction T with
  | zero =>
    simp_rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) Ω_ext) pEta0).trans h0
  | succ T ih =>
    let split : (Fin (T + 2) → Ω_ext) ≃ (Fin (T + 1) → Ω_ext) × Ω_ext :=
      { toFun := fun η ↦ (Fin.init η, η (Fin.last (T + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun η ↦ Fin.snoc_init_self η
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (η' : Fin (T + 1) → Ω_ext) (e : Ω_ext),
        pEta0 ((split.symm (η', e)) 0) *
          (∏ t : Fin (T + 1), K ((split.symm (η', e)) t.castSucc) ((split.symm (η', e)) t.succ)) =
        (pEta0 (η' 0) * ∏ t : Fin T, K (η' t.castSucc) (η' t.succ)) *
          K (η' (Fin.last T)) e := fun η' e ↦ by
      dsimp [split]
      rw [Fin.snoc_apply_zero, Fin.prod_univ_castSucc]
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; ring
    simp_rw [hsplit, ← Finset.mul_sum, hK, mul_one]
    exact ih

/-- Whenever policy prior, matrix prior, initial external prior, transition kernel, and
observation likelihood are normalized, `pomdpGenerativeModel` is a probability distribution. -/
theorem isProbDist_pomdpGenerativeModel {Ω_obs Ω_ext Θ Ω_act : Type*}
    [Fintype Ω_obs] [Fintype Ω_ext] [Fintype Θ] [Fintype Ω_act] (T : ℕ)
    {pAlpha : (Fin (T + 1) → Ω_act) → ℝ} {pA : Θ → ℝ} {pEta0 : Ω_ext → ℝ}
    {pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ} {pObs : Ω_ext → Θ → Ω_obs → ℝ}
    (hpAlpha : IsProbDist pAlpha) (hpA : IsProbDist pA) (hpEta0 : IsProbDist pEta0)
    (hpTrans : ∀ e α, IsProbDist (pTrans e α)) (hpObs : ∀ e A, IsProbDist (pObs e A)) :
    IsProbDist (fun z : (Fin (T + 1) → Ω_obs) × (Fin (T + 1) → Ω_ext) × Θ ×
        (Fin (T + 1) → Ω_act) ↦
      pomdpGenerativeModel T pAlpha pA pEta0 pTrans pObs z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  rw [isProbDist_iff]
  refine ⟨fun ⟨ω, η, A, α⟩ ↦ ?_, ?_⟩
  · rw [pomdpGenerativeModel_def]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hpAlpha.nonneg α) (hpA.nonneg A))
      (hpEta0.nonneg (η 0))) (Finset.prod_nonneg fun t _ ↦ (hpTrans _ α).nonneg _))
      (Finset.prod_nonneg fun t _ ↦ (hpObs _ A).nonneg _)
  · let e : ((Fin (T + 1) → Ω_obs) × (Fin (T + 1) → Ω_ext) × Θ × (Fin (T + 1) → Ω_act)) ≃
        ((Fin (T + 1) → Ω_act) × Θ × (Fin (T + 1) → Ω_ext) × (Fin (T + 1) → Ω_obs)) :=
      { toFun := fun ⟨ω, η, A, α⟩ ↦ (α, A, η, ω)
        invFun := fun ⟨α, A, η, ω⟩ ↦ (ω, η, A, α)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk, pomdpGenerativeModel_def]
    have hsumObs : ∀ (η : Fin (T + 1) → Ω_ext) (A : Θ),
        (∑ ω : Fin (T + 1) → Ω_obs, ∏ t : Fin (T + 1), pObs (η t) A (ω t)) = 1 := fun η A ↦ by
      rw [← Fintype.prod_sum (fun t o ↦ pObs (η t) A o)]
      exact Finset.prod_eq_one fun t _ ↦ (hpObs (η t) A).sum_eq_one
    have hinner : ∀ (α : Fin (T + 1) → Ω_act) (A : Θ),
        (∑ η : Fin (T + 1) → Ω_ext, ∑ ω : Fin (T + 1) → Ω_obs,
          pAlpha α * pA A * pEta0 (η 0) *
            (∏ t : Fin T, pTrans (η t.castSucc) α (η t.succ)) *
            (∏ t : Fin (T + 1), pObs (η t) A (ω t))) = pAlpha α * pA A := fun α A ↦ by
      simp_rw [mul_assoc]
      have hsum_ω : ∀ η : Fin (T + 1) → Ω_ext,
          (∑ ω : Fin (T + 1) → Ω_obs,
            pAlpha α * (pA A * (pEta0 (η 0) *
              ((∏ t : Fin T, pTrans (η t.castSucc) α (η t.succ)) *
                ∏ t : Fin (T + 1), pObs (η t) A (ω t))))) =
            pAlpha α * (pA A * (pEta0 (η 0) *
              ∏ t : Fin T, pTrans (η t.castSucc) α (η t.succ))) := fun η ↦ by
        simp_rw [← Finset.mul_sum, hsumObs, mul_one]
      simp_rw [hsum_ω, ← Finset.mul_sum,
        sum_markovEta_eq_one T hpEta0.sum_eq_one (fun e ↦ (hpTrans e α).sum_eq_one), mul_one]
    simp_rw [hinner, ← Finset.mul_sum, hpA.sum_eq_one, mul_one, hpAlpha.sum_eq_one]

private lemma vfe_two_arg_eq_discreteKLDiv_sub_log {Z : Type*} [Fintype Z]
    {q₁ q₂ p_cond : Z → ℝ} {p_obs : ℝ} (hq₁ : IsProbDist q₁) (hp_obs : 0 < p_obs)
    (hp_cond : ∀ z, 0 ≤ p_cond z) (hq₂ : ∀ z, 0 ≤ q₂ z)
    (hsupp_p : ∀ z, p_cond z = 0 → q₁ z = 0) (hsupp_q : ∀ z, q₂ z = 0 → q₁ z = 0) :
    (∑ z : Z, q₁ z * (-Real.log (p_cond z * p_obs))) - ∑ z : Z, q₁ z * (-Real.log (q₂ z)) =
      discreteKLDiv q₁ p_cond - Real.log p_obs - ∑ z : Z, q₁ z * Real.log (q₁ z / q₂ z) := by
  rw [discreteKLDiv_eq_sum]
  have hlog : Real.log p_obs = ∑ z : Z, q₁ z * Real.log p_obs := by
    rw [← Finset.sum_mul, hq₁.sum_eq_one, one_mul]
  rw [hlog, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hqz : q₁ z = 0
  · simp [hqz]
  · have hq₁_pos : 0 < q₁ z := lt_of_le_of_ne (hq₁.nonneg z) (Ne.symm hqz)
    have hpc : p_cond z ≠ 0 := mt (hsupp_p z) hqz
    have hpc_pos : 0 < p_cond z := lt_of_le_of_ne (hp_cond z) (Ne.symm hpc)
    have hq₂_ne : q₂ z ≠ 0 := mt (hsupp_q z) hqz
    have hq₂_pos : 0 < q₂ z := lt_of_le_of_ne (hq₂ z) (Ne.symm hq₂_ne)
    rw [Real.log_mul hpc_pos.ne' hp_obs.ne', Real.log_div hq₁_pos.ne' hpc_pos.ne',
      Real.log_div hq₁_pos.ne' hq₂_pos.ne']
    ring

/-- Path-space Active Inference Variational Free Energy (VFE)
$$\mathcal{F}[\omega^\gamma, \alpha^\gamma, \bm{x}^\gamma] =
\mathbb{E}_{q_{\mathrm{post}}}[-\log p(\eta^\Gamma, \omega^\gamma, \alpha^\gamma)] -
\mathbb{E}_{q_{\mathrm{post}}}[-\log q_{\mathrm{int}}(\eta^\Gamma)]$$
(Section 3.3.2.2). -/
def activeInferenceVFE {Ω_extPath : Type*} [Fintype Ω_extPath]
    (q_post q_int p_joint : Ω_extPath → ℝ) : ℝ :=
  (∑ η : Ω_extPath, q_post η * (-Real.log (p_joint η))) -
    ∑ η : Ω_extPath, q_post η * (-Real.log (q_int η))

/-- Unfolding lemma for `activeInferenceVFE`. -/
lemma activeInferenceVFE_def {Ω_extPath : Type*} [Fintype Ω_extPath]
    (q_post q_int p_joint : Ω_extPath → ℝ) :
    activeInferenceVFE q_post q_int p_joint =
      (∑ η : Ω_extPath, q_post η * (-Real.log (p_joint η))) -
        ∑ η : Ω_extPath, q_post η * (-Real.log (q_int η)) := by rfl

/-- General KL decomposition of `activeInferenceVFE` for a probability distribution `q_post` and
nonnegative `p_cond`, `q_int` (`3_bays.tex:462-485`):
$\mathcal{F} = \mathcal{D}(q_{\mathrm{post}} \parallel p_{\mathrm{cond}})
- \log p_{\mathrm{obs}} -
\mathbb{E}_{q_{\mathrm{post}}}[\log(q_{\mathrm{post}} / q_{\mathrm{int}})]$. -/
theorem activeInferenceVFE_eq_discreteKLDiv_sub_log {Ω_extPath : Type*} [Fintype Ω_extPath]
    {q_post q_int p_cond : Ω_extPath → ℝ} {p_obs : ℝ}
    (hq : IsProbDist q_post) (hp_obs : 0 < p_obs)
    (hp_cond : ∀ η, 0 ≤ p_cond η) (hq_int : ∀ η, 0 ≤ q_int η)
    (hsupp_p : ∀ η, p_cond η = 0 → q_post η = 0)
    (hsupp_i : ∀ η, q_int η = 0 → q_post η = 0) :
    activeInferenceVFE q_post q_int (fun η ↦ p_cond η * p_obs) =
      discreteKLDiv q_post p_cond - Real.log p_obs -
        ∑ η : Ω_extPath, q_post η * Real.log (q_post η / q_int η) :=
  vfe_two_arg_eq_discreteKLDiv_sub_log hq hp_obs hp_cond hq_int hsupp_p hsupp_i

/-- Specialization of `activeInferenceVFE_eq_discreteKLDiv_sub_log` when `q_int = q_post`. -/
theorem activeInferenceVFE_eq_discreteKLDiv_sub_log_of_eq {Ω_extPath : Type*} [Fintype Ω_extPath]
    {q p_cond : Ω_extPath → ℝ} {p_obs : ℝ} (hq : IsProbDist q) (hp_obs : 0 < p_obs)
    (hp_cond : ∀ η, 0 ≤ p_cond η) (hsupp : ∀ η, p_cond η = 0 → q η = 0) :
    activeInferenceVFE q q (fun η ↦ p_cond η * p_obs) =
      discreteKLDiv q p_cond - Real.log p_obs := by
  rw [activeInferenceVFE_eq_discreteKLDiv_sub_log hq hp_obs hp_cond hq.nonneg hsupp (fun _ h ↦ h)]
  have hzero : ∀ η : Ω_extPath, q η * Real.log (q η / q η) = 0 := fun η ↦ by
    by_cases hqη : q η = 0
    · simp [hqη]
    · simp [div_self hqη]
  simp_rw [hzero, Finset.sum_const_zero, sub_zero]

/-- Path-space Expected Free Energy (EFE) expression
$$\mathcal{E}[\alpha^\gamma, \bm{x}^\gamma] =
\mathbb{E}_{p(\eta^\Gamma, \omega^\Gamma \mid \alpha^\gamma, \bm{x}^\gamma)}
[-\log p(\eta^\Gamma, \omega^\Gamma) + \log p(\eta^\Gamma \mid \alpha^\gamma, \omega^\gamma)]$$
(Section 3.3.2.2). -/
def activeInferenceEFE {Ω_extPath Ω_obsPath : Type*}
    [Fintype Ω_extPath] [Fintype Ω_obsPath]
    (p_cond_joint p_marg_ext_obs : Ω_extPath → Ω_obsPath → ℝ)
    (p_ext_given_act_obs : Ω_extPath → ℝ) : ℝ :=
  ∑ η : Ω_extPath, ∑ ω : Ω_obsPath,
    p_cond_joint η ω * (-Real.log (p_marg_ext_obs η ω) + Real.log (p_ext_given_act_obs η))

/-- Unfolding lemma for `activeInferenceEFE`. -/
lemma activeInferenceEFE_def {Ω_extPath Ω_obsPath : Type*}
    [Fintype Ω_extPath] [Fintype Ω_obsPath]
    (p_cond_joint p_marg_ext_obs : Ω_extPath → Ω_obsPath → ℝ)
    (p_ext_given_act_obs : Ω_extPath → ℝ) :
    activeInferenceEFE p_cond_joint p_marg_ext_obs p_ext_given_act_obs =
      ∑ η : Ω_extPath, ∑ ω : Ω_obsPath,
        p_cond_joint η ω *
          (-Real.log (p_marg_ext_obs η ω) + Real.log (p_ext_given_act_obs η)) := by rfl

/-- Corrected marginal-evidence identity corresponding to `\label{freeEns}`: holding $\omega^\gamma$
fixed and including $\alpha^\gamma$ in $p(\eta^\Gamma, \omega^\gamma, \alpha^\gamma) =
p(\eta^\Gamma \mid \alpha^\gamma, \omega^\gamma) p(\alpha^\gamma, \omega^\gamma)$ simplifies to
$-\log p(\alpha^\gamma, \omega^\gamma)$. -/
theorem activeInferenceEFE_fixed_obs_eq_neg_log {Ω_extPath : Type*} [Fintype Ω_extPath]
    {p_cond : Ω_extPath → ℝ} {p_act_obs : ℝ}
    (hp_cond : IsProbDist p_cond) (hp_act_obs : 0 < p_act_obs) :
    (∑ η : Ω_extPath, p_cond η *
        (-Real.log (p_cond η * p_act_obs) + Real.log (p_cond η))) =
      -Real.log p_act_obs := by
  have hterm : ∀ η : Ω_extPath,
      p_cond η * (-Real.log (p_cond η * p_act_obs) + Real.log (p_cond η)) =
        p_cond η * (-Real.log p_act_obs) := fun η ↦ by
    by_cases hη : p_cond η = 0
    · simp [hη]
    · rw [Real.log_mul hη hp_act_obs.ne']; ring
  simp_rw [hterm, ← Finset.sum_mul, hp_cond.sum_eq_one, one_mul]

/-- Path-space Generalized Free Energy (GFE) distinguishing the conditioning density `q_cond`
($q(\eta^\Gamma, \alpha^\Gamma \mid \bm{x}^\gamma)$) from the subjective density `q_subj`
($q(\eta^\Gamma, \alpha^\Gamma \mid \mu^\gamma)$) (`3_bays.tex:517-545`). -/
def generalizedFreeEnergy {Ω_extActPath : Type*} [Fintype Ω_extActPath]
    (q_cond q_subj p_joint : Ω_extActPath → ℝ) : ℝ :=
  (∑ z : Ω_extActPath, q_cond z * (-Real.log (p_joint z))) -
    ∑ z : Ω_extActPath, q_cond z * (-Real.log (q_subj z))

/-- Unfolding lemma for `generalizedFreeEnergy`. -/
lemma generalizedFreeEnergy_def {Ω_extActPath : Type*} [Fintype Ω_extActPath]
    (q_cond q_subj p_joint : Ω_extActPath → ℝ) :
    generalizedFreeEnergy q_cond q_subj p_joint =
      (∑ z : Ω_extActPath, q_cond z * (-Real.log (p_joint z))) -
        ∑ z : Ω_extActPath, q_cond z * (-Real.log (q_subj z)) := by rfl

/-- When `q_subj = q_cond`, `generalizedFreeEnergy` admits the Helmholtz energy–entropy form. -/
theorem generalizedFreeEnergy_eq_helmholtz_of_eq {Ω_extActPath : Type*} [Fintype Ω_extActPath]
    (q_cond p_joint : Ω_extActPath → ℝ) :
    generalizedFreeEnergy q_cond q_cond p_joint =
      (∑ z : Ω_extActPath, q_cond z * (-Real.log (p_joint z))) -
        finiteShannonEntropy q_cond := by
  rw [generalizedFreeEnergy_def, finiteShannonEntropy_def]
  simp_rw [mul_neg, Finset.sum_neg_distrib]

/-- KL divergence decomposition of `generalizedFreeEnergy` for a probability distribution `q_cond`
and nonnegative `p_cond`, `q_subj` (`3_bays.tex:517-545`). -/
theorem generalizedFreeEnergy_eq_discreteKLDiv_sub_log {Ω_extActPath : Type*}
    [Fintype Ω_extActPath] {q_cond q_subj p_cond : Ω_extActPath → ℝ} {p_obs : ℝ}
    (hq : IsProbDist q_cond) (hp_obs : 0 < p_obs)
    (hp_cond : ∀ z, 0 ≤ p_cond z) (hq_subj : ∀ z, 0 ≤ q_subj z)
    (hsupp_p : ∀ z, p_cond z = 0 → q_cond z = 0)
    (hsupp_s : ∀ z, q_subj z = 0 → q_cond z = 0) :
    generalizedFreeEnergy q_cond q_subj (fun z ↦ p_cond z * p_obs) =
      discreteKLDiv q_cond p_cond - Real.log p_obs -
        ∑ z : Ω_extActPath, q_cond z * Real.log (q_cond z / q_subj z) :=
  vfe_two_arg_eq_discreteKLDiv_sub_log hq hp_obs hp_cond hq_subj hsupp_p hsupp_s

/-- **Shared minimizer of VFE and GFE** (`3_bays.tex:563`, `\cite{friston23}`): when an internal
path `x*` induces $q_{\mathrm{ext}}(x^*) = p(\eta^\Gamma \mid \omega^\gamma, \alpha^\gamma)$ and
$q_{\mathrm{act}}(x^*) = p(\alpha^\Gamma \mid \omega^\gamma)$, `x*` simultaneously minimizes both
`activeInferenceVFE` and `generalizedFreeEnergy` across all internal paths `x`. -/
theorem generalizedFreeEnergy_shared_minimizer
    {Ω_intPath Ω_extPath Ω_actPath : Type*}
    [Fintype Ω_extPath] [Fintype Ω_actPath]
    {q_ext : Ω_intPath → Ω_extPath → ℝ} {q_act : Ω_intPath → Ω_actPath → ℝ}
    {p_ext_given_ωα : Ω_extPath → ℝ} {p_act_given_ω : Ω_actPath → ℝ}
    {p_ωα p_ω : ℝ} (hp_ext : IsProbDist p_ext_given_ωα) (hp_act : IsProbDist p_act_given_ω)
    (hp_ωα : 0 < p_ωα) (hp_ω : 0 < p_ω)
    (hq_ext : ∀ x, IsProbDist (q_ext x)) (hq_act : ∀ x, IsProbDist (q_act x))
    (hsupp_ext : ∀ x η, p_ext_given_ωα η = 0 → q_ext x η = 0)
    (hsupp_act : ∀ x α, p_act_given_ω α = 0 → q_act x α = 0)
    {x_star : Ω_intPath}
    (hx_ext : q_ext x_star = p_ext_given_ωα) (hx_act : q_act x_star = p_act_given_ω)
    (x : Ω_intPath) :
    activeInferenceVFE (q_ext x_star) (q_ext x_star) (fun η ↦ p_ext_given_ωα η * p_ωα) ≤
      activeInferenceVFE (q_ext x) (q_ext x) (fun η ↦ p_ext_given_ωα η * p_ωα) ∧
    generalizedFreeEnergy (fun z : Ω_extPath × Ω_actPath ↦ q_ext x_star z.1 * q_act x_star z.2)
      (fun z ↦ q_ext x_star z.1 * q_act x_star z.2)
      (fun z ↦ p_ext_given_ωα z.1 * p_act_given_ω z.2 * p_ω) ≤
    generalizedFreeEnergy (fun z : Ω_extPath × Ω_actPath ↦ q_ext x z.1 * q_act x z.2)
      (fun z ↦ q_ext x z.1 * q_act x z.2)
      (fun z ↦ p_ext_given_ωα z.1 * p_act_given_ω z.2 * p_ω) := by
  have hprod : ∀ a : Ω_extPath → ℝ, ∀ b : Ω_actPath → ℝ, IsProbDist a → IsProbDist b →
      IsProbDist (fun z : Ω_extPath × Ω_actPath ↦ a z.1 * b z.2) := fun a b ha hb ↦ by
    rw [isProbDist_iff]
    refine ⟨fun z ↦ mul_nonneg (ha.nonneg z.1) (hb.nonneg z.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hb.sum_eq_one, mul_one, ha.sum_eq_one]
  have hp_prod := hprod p_ext_given_ωα p_act_given_ω hp_ext hp_act
  have hq_prod : ∀ y, IsProbDist (fun z : Ω_extPath × Ω_actPath ↦ q_ext y z.1 * q_act y z.2) :=
    fun y ↦ hprod _ _ (hq_ext y) (hq_act y)
  have hsupp_prod : ∀ (y : Ω_intPath) (z : Ω_extPath × Ω_actPath),
      p_ext_given_ωα z.1 * p_act_given_ω z.2 = 0 →
      q_ext y z.1 * q_act y z.2 = 0 := fun y z h ↦ by
    rcases mul_eq_zero.mp h with h1 | h2
    · exact mul_eq_zero.mpr (Or.inl (hsupp_ext y z.1 h1))
    · exact mul_eq_zero.mpr (Or.inr (hsupp_act y z.2 h2))
  have hgfe_eq : ∀ y,
      generalizedFreeEnergy (fun z : Ω_extPath × Ω_actPath ↦ q_ext y z.1 * q_act y z.2)
        (fun z ↦ q_ext y z.1 * q_act y z.2)
        (fun z ↦ p_ext_given_ωα z.1 * p_act_given_ω z.2 * p_ω) =
      discreteKLDiv (fun z : Ω_extPath × Ω_actPath ↦ q_ext y z.1 * q_act y z.2)
        (fun z ↦ p_ext_given_ωα z.1 * p_act_given_ω z.2) - Real.log p_ω := fun y ↦ by
    rw [generalizedFreeEnergy_eq_discreteKLDiv_sub_log (hq_prod y) hp_ω hp_prod.nonneg
      (hq_prod y).nonneg (hsupp_prod y) (fun _ h ↦ h)]
    have hzero : ∀ z : Ω_extPath × Ω_actPath,
        (q_ext y z.1 * q_act y z.2) *
          Real.log ((q_ext y z.1 * q_act y z.2) / (q_ext y z.1 * q_act y z.2)) = 0 := fun z ↦ by
      by_cases hz : q_ext y z.1 * q_act y z.2 = 0
      · simp [hz]
      · simp [div_self hz]
    simp_rw [hzero, Finset.sum_const_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [activeInferenceVFE_eq_discreteKLDiv_sub_log_of_eq (hq_ext x_star) hp_ωα hp_ext.nonneg
        (hsupp_ext x_star),
      activeInferenceVFE_eq_discreteKLDiv_sub_log_of_eq (hq_ext x) hp_ωα hp_ext.nonneg
        (hsupp_ext x), hx_ext, discreteKLDiv_self]
    have hkl : 0 ≤ discreteKLDiv (q_ext x) p_ext_given_ωα :=
      discreteKLDiv_nonneg (hq_ext x).nonneg hp_ext.nonneg (hq_ext x).sum_eq_one
        hp_ext.sum_eq_one (hsupp_ext x)
    linarith
  · rw [hgfe_eq x_star, hgfe_eq x]
    have hfun : (fun z : Ω_extPath × Ω_actPath ↦ q_ext x_star z.1 * q_act x_star z.2) =
        fun z ↦ p_ext_given_ωα z.1 * p_act_given_ω z.2 := by
      ext z; rw [hx_ext, hx_act]
    rw [hfun, discreteKLDiv_self]
    have hkl : 0 ≤ discreteKLDiv (fun z : Ω_extPath × Ω_actPath ↦ q_ext x z.1 * q_act x z.2)
        (fun z ↦ p_ext_given_ωα z.1 * p_act_given_ω z.2) :=
      discreteKLDiv_nonneg (hq_prod x).nonneg hp_prod.nonneg (hq_prod x).sum_eq_one
        hp_prod.sum_eq_one (hsupp_prod x)
    linarith

/-- Discrete POMDP Variational Free Energy (VFE) on prefix generative model `pomdpPrefixMarginal`
(`3_bays.tex:569-597`). -/
def discretePomdpVFE {Ω_obs Ω_ext Θ Ω_act : Type*}
    [Fintype Ω_ext] [Fintype Θ] [Fintype Ω_act] (T : ℕ) (t : Fin (T + 1))
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs)
    (q : (Fin (T + 1) → Ω_ext) × Θ × (Fin (T + 1) → Ω_act) → ℝ) : ℝ :=
  variationalFreeEnergy q fun z ↦
    pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2

/-- Marginal prefix observation evidence $\mathbb{P}(\omega^{0:t})$ from `pomdpPrefixMarginal`. -/
def pomdpPrefixEvidence {Ω_obs Ω_ext Θ Ω_act : Type*}
    [Fintype Ω_ext] [Fintype Θ] [Fintype Ω_act] (T : ℕ) (t : Fin (T + 1))
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs) : ℝ :=
  ∑ z : (Fin (T + 1) → Ω_ext) × Θ × (Fin (T + 1) → Ω_act),
    pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2

/-- Exact Bayes posterior $\mathbb{P}(\eta^{0:T}, A, \alpha^{0:T} \mid \omega^{0:t})$ induced by
`pomdpPrefixMarginal`. -/
def pomdpPrefixPosterior {Ω_obs Ω_ext Θ Ω_act : Type*}
    [Fintype Ω_ext] [Fintype Θ] [Fintype Ω_act] (T : ℕ) (t : Fin (T + 1))
    (pAlpha : (Fin (T + 1) → Ω_act) → ℝ) (pA : Θ → ℝ) (pEta0 : Ω_ext → ℝ)
    (pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (ω : Fin (T + 1) → Ω_obs) (z : (Fin (T + 1) → Ω_ext) × Θ × (Fin (T + 1) → Ω_act)) : ℝ :=
  pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2 /
    pomdpPrefixEvidence T t pAlpha pA pEta0 pTrans pObs ω

/-- Exact posterior-KL plus sensory-surprisal decomposition of `discretePomdpVFE` for a
probability distribution `q` and nonnegative generative-model factors. -/
theorem discretePomdpVFE_eq_posteriorKL_sub_logEvidence {Ω_obs Ω_ext Θ Ω_act : Type*}
    [Fintype Ω_ext] [Fintype Θ] [Fintype Ω_act] (T : ℕ) (t : Fin (T + 1))
    {pAlpha : (Fin (T + 1) → Ω_act) → ℝ} {pA : Θ → ℝ} {pEta0 : Ω_ext → ℝ}
    {pTrans : Ω_ext → (Fin (T + 1) → Ω_act) → Ω_ext → ℝ} {pObs : Ω_ext → Θ → Ω_obs → ℝ}
    {ω : Fin (T + 1) → Ω_obs} {q : (Fin (T + 1) → Ω_ext) × Θ × (Fin (T + 1) → Ω_act) → ℝ}
    (hq : IsProbDist q) (hpAlpha : ∀ α, 0 ≤ pAlpha α) (hpA : ∀ A, 0 ≤ pA A)
    (hpEta0 : ∀ e, 0 ≤ pEta0 e) (hpTrans : ∀ e α e', 0 ≤ pTrans e α e')
    (hpObs : ∀ e A o, 0 ≤ pObs e A o)
    (hpos : 0 < pomdpPrefixEvidence T t pAlpha pA pEta0 pTrans pObs ω)
    (hsupp : ∀ z, pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2 = 0 →
      q z = 0) :
    discretePomdpVFE T t pAlpha pA pEta0 pTrans pObs ω q =
      discreteKLDiv q (pomdpPrefixPosterior T t pAlpha pA pEta0 pTrans pObs ω) -
        Real.log (pomdpPrefixEvidence T t pAlpha pA pEta0 pTrans pObs ω) := by
  let Z := (Fin (T + 1) → Ω_ext) × Θ × (Fin (T + 1) → Ω_act)
  rw [discretePomdpVFE, variationalFreeEnergy_def, elbo_def, discreteKLDiv_eq_sum]
  have hlog : Real.log (pomdpPrefixEvidence T t pAlpha pA pEta0 pTrans pObs ω) =
      ∑ z : Z, q z * Real.log (pomdpPrefixEvidence T t pAlpha pA pEta0 pTrans pObs ω) := by
    rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  rw [hlog, neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hqz : q z = 0
  · simp [hqz]
  · have hqz_pos : 0 < q z := lt_of_le_of_ne (hq.nonneg z) (Ne.symm hqz)
    have hm : pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2 ≠ 0 :=
      mt (hsupp z) hqz
    have hm_nonneg :
        0 ≤ pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2 := by
      unfold pomdpPrefixMarginal
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hpAlpha z.2.2) (hpA z.2.1))
        (hpEta0 (z.1 0))) (Finset.prod_nonneg fun s _ ↦ hpTrans _ _ _))
        (Finset.prod_nonneg fun s _ ↦ hpObs _ _ _)
    have hm_pos : 0 < pomdpPrefixMarginal T t pAlpha pA pEta0 pTrans pObs ω z.1 z.2.1 z.2.2 :=
      lt_of_le_of_ne hm_nonneg (Ne.symm hm)
    have hp_pos : 0 < pomdpPrefixPosterior T t pAlpha pA pEta0 pTrans pObs ω z :=
      div_pos hm_pos hpos
    rw [Real.log_div hqz_pos.ne' hp_pos.ne', pomdpPrefixPosterior,
      Real.log_div hm_pos.ne' hpos.ne']
    ring

/-- Literal `3_bays.tex:600-625` discrete POMDP EFE formula containing $\bm{x}^{0:T}$ and
unaveraged $\omega^{0:T}$ (see `Errata.lean` for the comparison with $\eta^{0:T}$). -/
def discretePomdpEFELiteral {Ω_extPath Θ Ω_intPath Ω_obsPath : Type*}
    [Fintype Ω_extPath] [Fintype Θ] [Fintype Ω_intPath]
    (q_extA : Ω_extPath × Θ → ℝ)
    (p_int_given_obsA : Ω_obsPath → Θ → Ω_intPath → ℝ)
    (p_joint_int_obs_A : Ω_intPath → Ω_obsPath → Θ → ℝ) (ω : Ω_obsPath) : ℝ :=
  (∑ z : Ω_extPath × Θ, ∑ x : Ω_intPath,
      q_extA z * p_int_given_obsA ω z.2 x * (-Real.log (p_joint_int_obs_A x ω z.2))) -
    ∑ z : Ω_extPath × Θ, ∑ x : Ω_intPath,
      q_extA z * p_int_given_obsA ω z.2 x * (-Real.log (q_extA z))

/-- Unfolding lemma for `discretePomdpEFELiteral`. -/
lemma discretePomdpEFELiteral_def {Ω_extPath Θ Ω_intPath Ω_obsPath : Type*}
    [Fintype Ω_extPath] [Fintype Θ] [Fintype Ω_intPath]
    (q_extA : Ω_extPath × Θ → ℝ)
    (p_int_given_obsA : Ω_obsPath → Θ → Ω_intPath → ℝ)
    (p_joint_int_obs_A : Ω_intPath → Ω_obsPath → Θ → ℝ) (ω : Ω_obsPath) :
    discretePomdpEFELiteral q_extA p_int_given_obsA p_joint_int_obs_A ω =
      (∑ z : Ω_extPath × Θ, ∑ x : Ω_intPath,
          q_extA z * p_int_given_obsA ω z.2 x * (-Real.log (p_joint_int_obs_A x ω z.2))) -
        ∑ z : Ω_extPath × Θ, ∑ x : Ω_intPath,
          q_extA z * p_int_given_obsA ω z.2 x * (-Real.log (q_extA z)) := by rfl

/-- Repaired discrete POMDP Expected Free Energy (EFE) for policy $\alpha^{0:T}$, averaging over
future observations $\omega^{0:T}$ via `pomdpGenerativeModel`'s observation likelihood factor
$\prod_{t=0}^T \mathbb{P}(\omega^t \mid \eta^t, A)$ (`3_bays.tex:600-625`, `\cite{daCosta20}`). -/
def discretePomdpEFE {Ω_obs Ω_ext Θ : Type*}
    [Fintype Ω_obs] [Fintype Ω_ext] [Fintype Θ] (T : ℕ)
    (q_extA : (Fin (T + 1) → Ω_ext) × Θ → ℝ)
    (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (p_joint_obs_ext_A : (Fin (T + 1) → Ω_obs) → (Fin (T + 1) → Ω_ext) → Θ → ℝ) : ℝ :=
  (∑ z : (Fin (T + 1) → Ω_ext) × Θ, ∑ ω : Fin (T + 1) → Ω_obs,
      q_extA z * (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) *
        (-Real.log (p_joint_obs_ext_A ω z.1 z.2))) -
    ∑ z : (Fin (T + 1) → Ω_ext) × Θ, ∑ ω : Fin (T + 1) → Ω_obs,
      q_extA z * (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) * (-Real.log (q_extA z))

/-- Unfolding lemma for `discretePomdpEFE`. -/
lemma discretePomdpEFE_def {Ω_obs Ω_ext Θ : Type*}
    [Fintype Ω_obs] [Fintype Ω_ext] [Fintype Θ] (T : ℕ)
    (q_extA : (Fin (T + 1) → Ω_ext) × Θ → ℝ) (pObs : Ω_ext → Θ → Ω_obs → ℝ)
    (p_joint_obs_ext_A : (Fin (T + 1) → Ω_obs) → (Fin (T + 1) → Ω_ext) → Θ → ℝ) :
    discretePomdpEFE T q_extA pObs p_joint_obs_ext_A =
      (∑ z : (Fin (T + 1) → Ω_ext) × Θ, ∑ ω : Fin (T + 1) → Ω_obs,
          q_extA z * (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) *
            (-Real.log (p_joint_obs_ext_A ω z.1 z.2))) -
        ∑ z : (Fin (T + 1) → Ω_ext) × Θ, ∑ ω : Fin (T + 1) → Ω_obs,
          q_extA z * (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) * (-Real.log (q_extA z)) := by rfl

/-- Marginalizing $\omega^{0:T}$ reduces the entropy term of `discretePomdpEFE` to
$\mathcal{H}(q(\cdot \mid \alpha^{0:T}))$. -/
theorem discretePomdpEFE_eq_energy_sub_entropy {Ω_obs Ω_ext Θ : Type*}
    [Fintype Ω_obs] [Fintype Ω_ext] [Fintype Θ] (T : ℕ)
    {q_extA : (Fin (T + 1) → Ω_ext) × Θ → ℝ} {pObs : Ω_ext → Θ → Ω_obs → ℝ}
    (hpObs : ∀ e A, IsProbDist (pObs e A))
    (p_joint_obs_ext_A : (Fin (T + 1) → Ω_obs) → (Fin (T + 1) → Ω_ext) → Θ → ℝ) :
    discretePomdpEFE T q_extA pObs p_joint_obs_ext_A =
      (∑ z : (Fin (T + 1) → Ω_ext) × Θ, ∑ ω : Fin (T + 1) → Ω_obs,
          q_extA z * (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) *
            (-Real.log (p_joint_obs_ext_A ω z.1 z.2))) -
        finiteShannonEntropy q_extA := by
  rw [discretePomdpEFE_def, finiteShannonEntropy_def]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have h1 : ∀ z : (Fin (T + 1) → Ω_ext) × Θ,
      (∑ ω : Fin (T + 1) → Ω_obs,
        (∏ t : Fin (T + 1), pObs (z.1 t) z.2 (ω t)) * (-Real.log (q_extA z))) =
        -Real.log (q_extA z) := fun z ↦ by
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun t o ↦ pObs (z.1 t) z.2 o),
      Finset.prod_eq_one (fun t _ ↦ (hpObs (z.1 t) z.2).sum_eq_one), one_mul]
  simp_rw [h1, mul_neg, Finset.sum_neg_distrib]

/-- Softmax policy approximate posterior $Q(\alpha) = \sigma(-\mathcal{E}(\alpha)) =
\frac{e^{-\mathcal{E}(\alpha)}}{\sum_{\alpha'} e^{-\mathcal{E}(\alpha')}}$
(`3_bays.tex:628`, `\cite{daCosta20}`). -/
def softmaxPolicyPosterior {Pol : Type*} [Fintype Pol] (efe : Pol → ℝ) (α : Pol) : ℝ :=
  Real.exp (-efe α) / ∑ α' : Pol, Real.exp (-efe α')

/-- Unfolding lemma for `softmaxPolicyPosterior`. -/
lemma softmaxPolicyPosterior_def {Pol : Type*} [Fintype Pol] (efe : Pol → ℝ) (α : Pol) :
    softmaxPolicyPosterior efe α =
      Real.exp (-efe α) / ∑ α' : Pol, Real.exp (-efe α') := by rfl

/-- On any nonempty policy space, `softmaxPolicyPosterior` is strictly positive everywhere. -/
theorem softmaxPolicyPosterior_pos {Pol : Type*} [Fintype Pol] [Nonempty Pol] (efe : Pol → ℝ)
    (α : Pol) :
    0 < softmaxPolicyPosterior efe α :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- On any nonempty policy space, `softmaxPolicyPosterior` is a probability distribution. -/
theorem isProbDist_softmaxPolicyPosterior {Pol : Type*} [Fintype Pol] [Nonempty Pol]
    (efe : Pol → ℝ) :
    IsProbDist (softmaxPolicyPosterior efe) := by
  rw [isProbDist_iff]
  refine ⟨fun α ↦ (softmaxPolicyPosterior_pos efe α).le, ?_⟩
  simp_rw [softmaxPolicyPosterior_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Policies with lower expected free energy receive higher posterior probability under
`softmaxPolicyPosterior`. -/
theorem softmaxPolicyPosterior_antitone {Pol : Type*} [Fintype Pol] [Nonempty Pol] (efe : Pol → ℝ)
    {α₁ α₂ : Pol} (hle : efe α₁ ≤ efe α₂) :
    softmaxPolicyPosterior efe α₂ ≤ softmaxPolicyPosterior efe α₁ := by
  rw [softmaxPolicyPosterior_def, softmaxPolicyPosterior_def]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hle))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).le

end ActiveInference

end Papers.arxiv_2605_12536

end
