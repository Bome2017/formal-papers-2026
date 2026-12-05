module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.ScoreGapDynamics

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Time Termination for Case 1 Mirror Maps

Sections 3.1 and 4.1 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): finite-time termination of unregularized policy mirror descent when the
generating potential $\psi$ is differentiable at both endpoints $0$ and $1$ (`IsCase1 ψ`),
together with the uniform Bregman divergence bound `case1BoundConst` and explicit iteration upper
bounds.

## Main declarations

- `case1BoundConst`, `case1BoundConst_def`, `case1BoundConst_nonneg`: the Case 1 Bregman constant
  $C_\psi = 2 \sup_{p \in \Delta(\mathcal{A})} |\sum_a \psi(p(a))| +
  2 \sup_{x \in [0, 1]} |\psi'(x)|$.
- `policyBregmanDiv_le_case1BoundConst`: uniform upper bound $D_h(p \| q) \le C_\psi$ for all
  $p, q \in \Delta(\mathcal{A})$ in Case 1.
- `case1_finite_time_termination`: existence of a finite termination time $T_{\mathrm{ter}}$ at
  which $\pi_t = \pi_{T_{\mathrm{ter}}} \in \Pi^*$ for all $t \ge T_{\mathrm{ter}}$, along with
  both local-entrance-time and explicit $C_\psi$-based upper bounds.

## Source correspondence

- `main.tex`:
  - `\label{thm:case-1:finite-time}` (Section 3.1, lines 603–613, and Section 4.1,
    lines 1100–1134): `case1BoundConst`, `policyBregmanDiv_le_case1BoundConst`,
    `case1_finite_time_termination`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Uniform Bregman Bound Constant for Case 1 -/

section Case1BregmanBound

/-- Uniform Bregman divergence bound constant for differentiable-boundary mirror maps:
$C_\psi = 2 \sup_{p \in \Delta(\mathcal{A})} \left|\sum_{a \in \mathcal{A}} \psi(p(a))\right|
+ 2 \sup_{x \in [0, 1]} |\psi'(x)|$. -/
def case1BoundConst (A : Type*) [Fintype A] (ψ : ℝ → EReal) : ℝ :=
  2 * sSup (Set.range fun p : PMF A ↦ |∑ a : A, (ψ (p a).toReal).toReal|) +
    2 * sSup ((fun x : ℝ ↦ |deriv (fun z ↦ (ψ z).toReal) x|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `case1BoundConst`. -/
theorem case1BoundConst_def (A : Type*) [Fintype A] (ψ : ℝ → EReal) :
    case1BoundConst A ψ =
      2 * sSup (Set.range fun p : PMF A ↦ |∑ a : A, (ψ (p a).toReal).toReal|) +
        2 * sSup ((fun x : ℝ ↦ |deriv (fun z ↦ (ψ z).toReal) x|) '' Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Nonnegativity of `case1BoundConst`. -/
theorem case1BoundConst_nonneg (A : Type*) [Fintype A] (ψ : ℝ → EReal) :
    0 ≤ case1BoundConst A ψ := by
  rw [case1BoundConst_def]
  have hs1 : 0 ≤ sSup (Set.range fun p : PMF A ↦ |∑ a : A, (ψ (p a).toReal).toReal|) :=
    Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _
  have hs2 : 0 ≤ sSup ((fun x : ℝ ↦ |deriv (fun z ↦ (ψ z).toReal) x|) '' Set.Icc (0 : ℝ) 1) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _
  linarith

private lemma pmf_toReal_mem_Icc {A : Type*} (p : PMF A) (a : A) :
    (p a).toReal ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p a)

private lemma bddAbove_abs_sum_psi_pmf {A : Type*} [Fintype A] {ψ : ℝ → EReal}
    (hψ : IsAdmissiblePotential ψ) :
    BddAbove (Set.range fun p : PMF A ↦ |∑ a : A, (ψ (p a).toReal).toReal|) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn_toReal_Icc
  refine ⟨(Fintype.card A : ℝ) * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  calc |∑ a : A, (ψ (p a).toReal).toReal|
      ≤ ∑ a : A, |(ψ (p a).toReal).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, M := Finset.sum_le_sum fun a _ ↦ by
        simpa only [Real.norm_eq_abs] using hM (p a).toReal (pmf_toReal_mem_Icc p a)
    _ = (Fintype.card A : ℝ) * M := by simp

private lemma bddAbove_abs_deriv_Icc {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (h1 : IsCase1 ψ) :
    BddAbove ((fun x : ℝ ↦ |deriv (fun z ↦ (ψ z).toReal) x|) '' Set.Icc (0 : ℝ) 1) := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  refine ⟨max |g' 0| |g' 1|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_int : x ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
    hψ.convex_interior_dom.ordConnected.out h1.1 h1.2 hx
  have hlow : g' 0 ≤ g' x := deriv_le_deriv_of_mem_interior hψ h1.1 hx_int hx.1
  have hupp : g' x ≤ g' 1 := deriv_le_deriv_of_mem_interior hψ hx_int h1.2 hx.2
  have h0 : -max |g' 0| |g' 1| ≤ g' x := by
    have := (neg_le_abs (g' 0)).trans (le_max_left |g' 0| |g' 1|)
    linarith
  have h1' : g' x ≤ max |g' 0| |g' 1| :=
    hupp.trans ((le_abs_self (g' 1)).trans (le_max_right |g' 0| |g' 1|))
  exact abs_le.mpr ⟨h0, h1'⟩

/-- Uniform upper bound on the decomposable policy Bregman divergence $D_h(p \| q) \le C_\psi$
for differentiable-boundary mirror maps. -/
theorem policyBregmanDiv_le_case1BoundConst {A : Type*} [Fintype A]
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (h1 : IsCase1 ψ) (p q : PMF A) :
    policyBregmanDiv ψ p q ≤ case1BoundConst A ψ := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  let g' : ℝ → ℝ := deriv g
  let M₁ : ℝ := sSup (Set.range fun u : PMF A ↦ |∑ a : A, g (u a).toReal|)
  let M₂ : ℝ := sSup ((fun x : ℝ ↦ |g' x|) '' Set.Icc (0 : ℝ) 1)
  have hbdd1 : BddAbove (Set.range fun u : PMF A ↦ |∑ a : A, g (u a).toReal|) :=
    bddAbove_abs_sum_psi_pmf hψ
  have hbdd2 : BddAbove ((fun x : ℝ ↦ |g' x|) '' Set.Icc (0 : ℝ) 1) :=
    bddAbove_abs_deriv_Icc hψ h1
  have hp_le : |∑ a : A, g (p a).toReal| ≤ M₁ := le_csSup hbdd1 ⟨p, rfl⟩
  have hq_le : |∑ a : A, g (q a).toReal| ≤ M₁ := le_csSup hbdd1 ⟨q, rfl⟩
  have hM₂_nn : 0 ≤ M₂ := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _
  have hg'_le (a : A) : |g' (q a).toReal| ≤ M₂ :=
    le_csSup hbdd2 ⟨(q a).toReal, pmf_toReal_mem_Icc q a, rfl⟩
  have hl1_le : ∑ a : A, |(p a).toReal - (q a).toReal| ≤ 2 := by
    calc ∑ a : A, |(p a).toReal - (q a).toReal|
        ≤ ∑ a : A, ((p a).toReal + (q a).toReal) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
      _ = (∑ a : A, (p a).toReal) + (∑ a : A, (q a).toReal) := Finset.sum_add_distrib
      _ = 2 := by rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num
  have hlin_le : ∑ a : A, |g' (q a).toReal * ((p a).toReal - (q a).toReal)| ≤ 2 * M₂ := by
    calc ∑ a : A, |g' (q a).toReal * ((p a).toReal - (q a).toReal)|
        = ∑ a : A, |g' (q a).toReal| * |(p a).toReal - (q a).toReal| := by
          refine Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
      _ ≤ ∑ a : A, M₂ * |(p a).toReal - (q a).toReal| :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hg'_le a) (abs_nonneg _)
      _ = M₂ * ∑ a : A, |(p a).toReal - (q a).toReal| := (Finset.mul_sum _ _ _).symm
      _ ≤ M₂ * 2 := mul_le_mul_of_nonneg_left hl1_le hM₂_nn
      _ = 2 * M₂ := by ring
  have hdecomp : policyBregmanDiv ψ p q =
      (∑ a : A, g (p a).toReal) - (∑ a : A, g (q a).toReal) -
        ∑ a : A, g' (q a).toReal * ((p a).toReal - (q a).toReal) := by
    rw [policyBregmanDiv_def]
    simp_rw [bregman1D_def, Finset.sum_sub_distrib]
    rfl
  have hsum_abs : -(∑ a : A, g' (q a).toReal * ((p a).toReal - (q a).toReal)) ≤
      ∑ a : A, |g' (q a).toReal * ((p a).toReal - (q a).toReal)| :=
    (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)
  have hp_upp : ∑ a : A, g (p a).toReal ≤ M₁ := (le_abs_self _).trans hp_le
  have hq_upp : -(∑ a : A, g (q a).toReal) ≤ M₁ := (neg_le_abs _).trans hq_le
  rw [case1BoundConst_def]
  change policyBregmanDiv ψ p q ≤ 2 * M₁ + 2 * M₂
  linarith

end Case1BregmanBound

/-! ### Finite-Time Termination for Case 1 -/

section FiniteTimeTermination

private lemma abs_scoreGapAt_le_deriv_sub {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (h1 : IsCase1 ψ)
    {η : ℝ} {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) (k : ℕ) {s : S}
    (hs : s ∈ nontrivialStates P r hγ₀ hγ₁) :
    |scoreGapAt P r hγ₀ hγ₁ ψ π k s| ≤
      deriv (fun z ↦ (ψ z).toReal) 1 - deriv (fun z ↦ (ψ z).toReal) 0 := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  have hsub_ne := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
  have hopt_ne := optActionSet_nonempty P r hγ₀ hγ₁ s
  have hcoord_bd (a : A) : g' 0 ≤ g' (π k s a).toReal ∧ g' (π k s a).toReal ≤ g' 1 := by
    have ha_int := hseq.mem_interior hψ hπ₀ k s a
    have ha_icc := pmf_toReal_mem_Icc (π k s) a
    exact ⟨deriv_le_deriv_of_mem_interior hψ h1.1 ha_int ha_icc.1,
      deriv_le_deriv_of_mem_interior hψ ha_int h1.2 ha_icc.2⟩
  obtain ⟨aStar₀, haStar₀⟩ := optActionSet_nonempty P r hγ₀ hγ₁ s
  obtain ⟨a'₀, ha'₀⟩ := (suboptActionSet_nonempty_iff P r hγ₀ hγ₁).mpr hs
  have hinf_ge : g' 0 ≤ (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne
      (fun aStar ↦ g' (π k s aStar).toReal) :=
    Finset.le_inf' hopt_ne _ fun aStar _ ↦ (hcoord_bd aStar).1
  have hinf_le : (optActionSet P r hγ₀ hγ₁ s).inf' hopt_ne
      (fun aStar ↦ g' (π k s aStar).toReal) ≤ g' 1 :=
    (Finset.inf'_le (fun aStar ↦ g' (π k s aStar).toReal) haStar₀).trans (hcoord_bd aStar₀).2
  have hsup_ge : g' 0 ≤ (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne
      (fun a' ↦ g' (π k s a').toReal) :=
    (hcoord_bd a'₀).1.trans (Finset.le_sup' (fun a' ↦ g' (π k s a').toReal) ha'₀)
  have hsup_le : (suboptActionSet P r hγ₀ hγ₁ s).sup' hsub_ne
      (fun a' ↦ g' (π k s a').toReal) ≤ g' 1 :=
    Finset.sup'_le hsub_ne _ fun a' _ ↦ (hcoord_bd a').2
  rw [scoreGapAt_eq_of_mem P r hγ₀ hγ₁ ψ π k hs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite-time termination for differentiable-boundary mirror maps (`IsCase1 ψ`): PMD reaches an
optimal policy $\pi_{T_{\mathrm{ter}}} \in \Pi^*$ in finitely many iterations and remains constant
thereafter, with both the local-entrance-time bound and the explicit $C_\psi$ upper bound. -/
theorem case1_finite_time_termination {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ) (h1 : IsCase1 ψ)
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | ψ x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ ψ η π) :
    ∃ T_ter : ℕ,
      (∀ t ≥ T_ter, π t = π T_ter ∧ IsOptimalPolicy P r hγ₀ hγ₁ (π T_ter)) ∧
      T_ter ≤ localEntranceTime P r hγ₀ hγ₁ π (suboptGap P r hγ₀ hγ₁ hS / 4)
          (exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq
            (by positivity [suboptGap_pos P r hγ₀ hγ₁ hS])) +
        Nat.ceil (4 * (deriv (fun z ↦ (ψ z).toReal) 1 - deriv (fun z ↦ (ψ z).toReal) 0) /
          (η * suboptGap P r hγ₀ hγ₁ hS)) + 1 ∧
      T_ter ≤ Nat.ceil ((4 / suboptGap P r hγ₀ hγ₁ hS) *
          (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) +
        Nat.ceil (4 * (deriv (fun z ↦ (ψ z).toReal) 1 - deriv (fun z ↦ (ψ z).toReal) 0) /
          (η * suboptGap P r hγ₀ hγ₁ hS)) := by
  let Δ : ℝ := suboptGap P r hγ₀ hγ₁ hS
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  let σ : ℝ := Δ / 4
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ_lt : σ < Δ / 2 := by dsimp only [σ]; linarith
  have hex : ∃ k : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤ σ :=
    exists_norm_optValue_sub_le P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hσ
  let Tloc : ℕ := localEntranceTime P r hγ₀ hγ₁ π σ hex
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  let K : ℕ := Nat.ceil (4 * (g' 1 - g' 0) / (η * Δ))
  let T_ter : ℕ := Tloc + K + 1
  have hb_zero : ∀ s ∈ nontrivialStates P r hγ₀ hγ₁, suboptProb P r hγ₀ hγ₁ (π T_ter) s = 0 := by
    intro s hs
    by_contra hne
    have hb_T : 0 < suboptProb P r hγ₀ hγ₁ (π T_ter) s :=
      lt_of_le_of_ne (suboptProb_nonneg P r hγ₀ hγ₁ (π T_ter) s) (Ne.symm hne)
    have hb_pos : ∀ k : ℕ, Tloc ≤ k → k ≤ T_ter →
        0 < suboptProb P r hγ₀ hγ₁ (π k) s := by
      intro k hk_ge hk_le
      by_contra hle
      have hk0 : suboptProb P r hγ₀ hγ₁ (π k) s = 0 :=
        le_antisymm (not_lt.mp hle) (suboptProb_nonneg P r hγ₀ hγ₁ (π k) s)
      have h0 := suboptProb_eq_zero_of_le hψ hη hS hπ₀ hseq hσ.le hσ_lt hex hk_ge hk0 hk_le
      linarith
    have hstep (m : ℕ) (hm : m ≤ K + 1) :
        scoreGapAt P r hγ₀ hγ₁ ψ π Tloc s + (m : ℝ) * (η * (Δ - 2 * σ)) ≤
          scoreGapAt P r hγ₀ hγ₁ ψ π (Tloc + m) s := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hih := ih (Nat.le_of_succ_le hm)
        have hm_le : Tloc + (m + 1) ≤ T_ter := by dsimp only [T_ter]; omega
        have hb_m : 0 < suboptProb P r hγ₀ hγ₁ (π (Tloc + m + 1)) s :=
          hb_pos (Tloc + m + 1) (by omega) hm_le
        have hinc := scoreGapAt_add_one_ge_gap hψ hη hS hπ₀ hseq hσ.le hex
          (by omega : Tloc ≤ Tloc + m) hs hb_m
        have hcast : ((m + 1 : ℕ) : ℝ) * (η * (Δ - 2 * σ)) =
            (m : ℝ) * (η * (Δ - 2 * σ)) + η * (Δ - 2 * σ) := by
          push_cast; ring
        rw [hcast, ← Nat.add_assoc]
        linarith
    have hfinal := hstep (K + 1) le_rfl
    have hT_eq : Tloc + (K + 1) = T_ter := by dsimp only [T_ter]; omega
    rw [hT_eq] at hfinal
    have hgap_eq : η * (Δ - 2 * σ) = η * Δ / 2 := by dsimp only [σ]; ring
    have hK_ge : 4 * (g' 1 - g' 0) / (η * Δ) ≤ (K : ℝ) := Nat.le_ceil _
    have hmul_ge : 2 * (g' 1 - g' 0) ≤ (K : ℝ) * (η * Δ / 2) := by
      have hpos : 0 < η * Δ / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hK_ge hpos.le
      have heq : 4 * (g' 1 - g' 0) / (η * Δ) * (η * Δ / 2) = 2 * (g' 1 - g' 0) := by
        field_simp [hη.ne', hΔ.ne']; ring
      linarith
    have hbd_loc := abs_le.mp (abs_scoreGapAt_le_deriv_sub hψ h1 hπ₀ hseq Tloc hs)
    have hbd_ter := abs_le.mp (abs_scoreGapAt_le_deriv_sub hψ h1 hπ₀ hseq T_ter hs)
    have hprod_eq : ((K + 1 : ℕ) : ℝ) * (η * (Δ - 2 * σ)) =
        (K : ℝ) * (η * Δ / 2) + η * Δ / 2 := by
      rw [hgap_eq]; push_cast; ring
    rw [hprod_eq] at hfinal
    have hpos : 0 < η * Δ / 2 := by positivity
    linarith [hbd_loc.1, hbd_ter.2]
  obtain ⟨hopt, hstat⟩ :=
    isOptimalPolicy_and_eq_of_forall_suboptProb_eq_zero hψ hη.le hπ₀ hseq hb_zero
  refine ⟨T_ter, fun t ht ↦ ⟨hstat t ht, hstat t ht ▸ hopt⟩, le_rfl, ?_⟩
  obtain ⟨πStar, hstar⟩ := optimalPolicySet_nonempty P r hγ₀ hγ₁
  rw [mem_optimalPolicySet_iff] at hstar
  have hxiao := localEntranceTime_le_xiao P r hγ₀ hγ₁ hψ hη hr hπ₀ hseq hstar hσ hex
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hbreg_norm :
      ‖fun s ↦ policyBregmanDiv ψ (πStar s) (π 0 s)‖ ≤ case1BoundConst A ψ := by
    refine (pi_norm_le_iff_of_nonneg (case1BoundConst_nonneg A ψ)).mpr fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (policyBregmanDiv_nonneg hψ (πStar s) (π 0 s) (hπ₀ s))]
    exact policyBregmanDiv_le_case1BoundConst hψ h1 (πStar s) (π 0 s)
  have harg_le : (1 / σ) *
      (‖fun s ↦ policyBregmanDiv ψ (πStar s) (π 0 s)‖ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2) ≤
      (4 / Δ) * (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2) := by
    have hinv_eq : (1 / σ : ℝ) = 4 / Δ := by dsimp only [σ]; field_simp
    rw [hinv_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    gcongr
  have hceil_le : Nat.ceil ((1 / σ) *
      (‖fun s ↦ policyBregmanDiv ψ (πStar s) (π 0 s)‖ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) ≤
      Nat.ceil ((4 / Δ) * (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) :=
    Nat.ceil_mono harg_le
  have hrhs_pos :
      0 < (4 / Δ) * (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2) := by
    have h1' : 0 ≤ case1BoundConst A ψ / (η * (1 - γ)) :=
      div_nonneg (case1BoundConst_nonneg A ψ) (mul_nonneg hη.le h1γ.le)
    have h2' : 0 < (1 - γ)⁻¹ ^ 2 := by positivity
    exact mul_pos (by positivity) (by linarith)
  have hceil_pos :
      1 ≤ Nat.ceil ((4 / Δ) * (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) :=
    Nat.ceil_pos.mpr hrhs_pos
  have hTloc_le : Tloc ≤
      Nat.ceil ((4 / Δ) * (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) - 1 :=
    hxiao.trans (Nat.sub_le_sub_right hceil_le 1)
  change Tloc + K + 1 ≤
    Nat.ceil ((4 / Δ) * (case1BoundConst A ψ / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) + K
  omega

end FiniteTimeTermination

end Papers.arxiv_2607_11626
