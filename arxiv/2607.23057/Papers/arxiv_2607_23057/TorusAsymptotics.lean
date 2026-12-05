module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23057.KeyEstimatesFirstOrder
public import Papers.arxiv_2607_23057.KeyEstimatesSecondOrder
public import Papers.arxiv_2607_23057.TorusTestFunction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Asymptotically Sharp Weighted Hardy–Rellich Constants on the Flat Torus

Formalization of Theorem 1.3 (`\label{th3}`, `\eqref{mainc}`) and its supporting lower bound
iteration (`\eqref{k=l+1}`, `\eqref{lower}`) from Section 4.1 of Huang and Ye
(`arXiv:2607.23057v1`).

## Main declarations

* `Papers.arxiv_2607_23057.torusHardyRellichConst_succ_lower_bound`,
  `Papers.arxiv_2607_23057.le_liminf_torusHardyRellichConst_succ`: one-step lower bound
  $\liminf_{d \to \infty} C_{d, \ell+1, \ell, \eta} / d \ge \frac{1}{2}$ (`\eqref{k=l+1}`) for
  all $\ell \in \mathbb{N}$ and $\eta \ge 1$.
* `Papers.arxiv_2607_23057.torusHardyRellichConst_prod_le`: multiplicative chaining inequality
  $C_{d, \ell+m, \ell, \gamma} \ge \prod_{i=\ell}^{\ell+m-1}
  C_{d, i+1, i, \gamma - m + 1 + i - \ell}$.
* `Papers.arxiv_2607_23057.torusHardyRellichConst_lower_bound`,
  `Papers.arxiv_2607_23057.le_liminf_torusHardyRellichConst_div_pow`,
  `Papers.arxiv_2607_23057.limsup_torusHardyRellichConst_div_pow_le`: asymptotic lower and
  upper bounds (`\eqref{lower}` and `\eqref{upper}`).
* `Papers.arxiv_2607_23057.tendsto_torusHardyRellichConst_div_pow`: Theorem 1.3 (`\label{th3}`,
  `\eqref{mainc}`), showing $\lim_{d \to \infty} C_{d, k, \ell, \gamma} / d^{k-\ell} = 2^{\ell-k}$
  for all $0 < k - \ell \le \gamma$.

## Source correspondence

* Section 4.1 (`\eqref{k=l+1}`, chaining inequality, `\eqref{lower}`, `\eqref{upper}`):
  `Huang-Ye.tex` lines 653–712.
* Theorem 1.3 (`\label{th3}`, `\eqref{mainc}`): `Huang-Ye.tex` lines 227–236.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2607_23057

/-! ### One-Step Lower Bound (`\eqref{k=l+1}`) -/

section OneStepLowerBound

/-- **One-step asymptotic lower bound** (`\eqref{k=l+1}`, `Huang-Ye.tex` lines 657–661):
for every fixed $\eta \ge 1$ and $\ell \in \mathbb{N}$, there exists a sequence
$\theta : \mathbb{N} \to \mathbb{R}$ tending to $0$ such that
$\frac{1}{2}(1 - \theta(d)) \le C_{d, \ell+1, \ell, \eta} / d$ for all $d \ge 1$. -/
theorem torusHardyRellichConst_succ_lower_bound (l η : ℕ) (hη : 1 ≤ η) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧
      ∀ d : ℕ, 1 ≤ d →
        (1 / 2 : ℝ) * (1 - θ d) ≤ torusHardyRellichConst d (l + 1) l η / (d : ℝ) := by
  by_cases hl : Even l
  · obtain ⟨θ, hθ_lim, hθ_hardy⟩ := torus_firstOrder_hardy_weight η hη
    refine ⟨θ, hθ_lim, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [le_div_iff₀ hd_pos]
    have hcoeff : ((1 / 2 : ℝ) * (1 - θ d)) * (d : ℝ) = ((d : ℝ) / 2) * (1 - θ d) := by ring
    rw [hcoeff, torusHardyRellichConst_def]
    refine le_csSup (bddAbove_torusHardyRellichSet d (l + 1) l η hd) fun φ hφ ↦ ?_
    have hnat : 1 + 2 * (l / 2) = l + 1 := by
      obtain ⟨r, rfl⟩ := hl
      omega
    have hφ' : IsZeroMeanTorusSmooth d (1 + 2 * (l / 2) : ℕ) φ := by
      rwa [hnat]
    have hψ : IsZeroMeanTorusSmooth d 1 (torusLaplacianIter (l / 2) φ) :=
      isZeroMeanTorusSmooth_torusLaplacianIter (k := 1) (r := l / 2) hφ'
    have hhardy := hθ_hardy d (torusLaplacianIter (l / 2) φ) hψ
    have hexp : η + l - (l + 1) = η - 1 := by omega
    have hlhs :
        (fun x ↦ torusHighGradNormSq l φ x * (torusWeight d x) ^ (η + l - (l + 1))) =
          fun x ↦ (torusLaplacianIter (l / 2) φ x) ^ 2 * (torusWeight d x) ^ (η - 1) := by
      ext x
      rw [torusHighGradNormSq_even hl, hexp]
    have hrhs :
        (fun x ↦ torusHighGradNormSq (l + 1) φ x * (torusWeight d x) ^ η) =
          fun x ↦ torusGradSq (torusLaplacianIter (l / 2) φ) x * (torusWeight d x) ^ η := by
      ext x
      rw [torusHighGradNormSq_even_succ hl]
    rwa [hlhs, hrhs]
  · have hl_odd : Odd l := Nat.not_even_iff_odd.mp hl
    obtain ⟨θ, hθ_lim, hθ_rellich⟩ := torus_secondOrder_rellich_weight η hη
    refine ⟨θ, hθ_lim, fun d hd ↦ ?_⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [le_div_iff₀ hd_pos]
    have hcoeff : ((1 / 2 : ℝ) * (1 - θ d)) * (d : ℝ) = ((d : ℝ) / 2) * (1 - θ d) := by ring
    rw [hcoeff, torusHardyRellichConst_def]
    refine le_csSup (bddAbove_torusHardyRellichSet d (l + 1) l η hd) fun φ hφ ↦ ?_
    have hnat : 2 + 2 * (l / 2) = l + 1 := by
      obtain ⟨r, rfl⟩ := hl_odd
      omega
    have hφ' : IsZeroMeanTorusSmooth d (2 + 2 * (l / 2) : ℕ) φ := by
      rwa [hnat]
    have hψ : IsZeroMeanTorusSmooth d 2 (torusLaplacianIter (l / 2) φ) :=
      isZeroMeanTorusSmooth_torusLaplacianIter (k := 2) (r := l / 2) hφ'
    have hrellich := hθ_rellich d (torusLaplacianIter (l / 2) φ) hψ
    have hexp : η + l - (l + 1) = η - 1 := by omega
    have hlhs :
        (fun x ↦ torusHighGradNormSq l φ x * (torusWeight d x) ^ (η + l - (l + 1))) =
          fun x ↦ torusGradSq (torusLaplacianIter (l / 2) φ) x * (torusWeight d x) ^ (η - 1) := by
      ext x
      rw [torusHighGradNormSq_odd_eq hl_odd, hexp]
    have hrhs :
        (fun x ↦ torusHighGradNormSq (l + 1) φ x * (torusWeight d x) ^ η) =
          fun x ↦
            (torusLaplacian (torusLaplacianIter (l / 2) φ) x) ^ 2 * (torusWeight d x) ^ η := by
      ext x
      rw [torusHighGradNormSq_odd_succ hl_odd]
    rwa [hlhs, hrhs]

/-- **`liminf` formulation of the one-step lower bound** (`\eqref{k=l+1}`, `Huang-Ye.tex`
line 658): $\liminf_{d \to \infty} C_{d, \ell+1, \ell, \eta} / d \ge \frac{1}{2}$ for all
$\ell \in \mathbb{N}$ and $\eta \ge 1$. -/
theorem le_liminf_torusHardyRellichConst_succ (l η : ℕ) (hη : 1 ≤ η) :
    (1 / 2 : ℝ) ≤
      Filter.liminf (fun d : ℕ ↦ torusHardyRellichConst d (l + 1) l η / (d : ℝ)) atTop := by
  obtain ⟨θ, hθ_lim, hθ_le⟩ := torusHardyRellichConst_succ_lower_bound l η hη
  obtain ⟨U, hU_lim, hU_ge⟩ := torusHardyRellichConst_upper_bound l 1 η hη
  let L : ℕ → ℝ := fun d ↦ (1 / 2 : ℝ) * (1 - θ d)
  have hL_lim : Tendsto L atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [L] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).const_mul (1 / 2 : ℝ)
  have hU_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun d : ℕ ↦ torusHardyRellichConst d (l + 1) l η / (d : ℝ)) := by
    obtain ⟨B, hB⟩ := hU_lim.isBoundedUnder_le
    rw [Filter.eventually_map] at hB
    refine ⟨B, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, eventually_ge_atTop 1] with d hdB hd1
    have hd_pow : torusHardyRellichConst d (l + 1) l η / (d : ℝ) ^ 1 ≤ U d := hU_ge d hd1
    rw [pow_one] at hd_pow
    exact hd_pow.trans hdB
  have hle : ∀ᶠ d in atTop,
      L d ≤ torusHardyRellichConst d (l + 1) l η / (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    exact hθ_le d hd1
  calc
    (1 / 2 : ℝ) = Filter.liminf L atTop := hL_lim.liminf_eq.symm
    _ ≤ Filter.liminf (fun d : ℕ ↦ torusHardyRellichConst d (l + 1) l η / (d : ℝ)) atTop :=
        Filter.liminf_le_liminf hle hL_lim.isBoundedUnder_ge hU_bdd.isCobounded_flip

end OneStepLowerBound

/-! ### Multiplicative Chaining and Multi-Step Lower Bound (`\eqref{lower}`) -/

section MultiStepLowerBound

/-- Zero-step base case: $1 \le C_{d, \ell, \ell, \gamma}$ whenever $1 \le d$. -/
theorem torusHardyRellichConst_self_ge_one {d : ℕ} (hd : 1 ≤ d) (l γ : ℕ) :
    1 ≤ torusHardyRellichConst d l l γ := by
  rw [torusHardyRellichConst_def]
  refine le_csSup (bddAbove_torusHardyRellichSet d l l γ hd) fun φ _ ↦ ?_
  simp only [Nat.add_sub_cancel, one_mul, le_refl]

/-- Single-step multiplicative chaining inequality:
$C_{d, \ell+m+1, \ell+m, \gamma} C_{d, \ell+m, \ell, \gamma-1} \le C_{d, \ell+m+1, \ell, \gamma}$
for $d \ge 1$ and $m + 1 \le \gamma$. -/
theorem torusHardyRellichConst_chain_step {d : ℕ} (hd : 1 ≤ d) (l m γ : ℕ)
    (hγ : m + 1 ≤ γ) :
    torusHardyRellichConst d (l + m + 1) (l + m) γ *
        torusHardyRellichConst d (l + m) l (γ - 1) ≤
      torusHardyRellichConst d (l + m + 1) l γ := by
  rw [torusHardyRellichConst_def]
  refine le_csSup (bddAbove_torusHardyRellichSet d (l + m + 1) l γ hd) fun φ hφ ↦ ?_
  have hle_order : ((l + m : ℕ) : ℕ∞ω) ≤ ((l + m + 1 : ℕ) : ℕ∞ω) := by
    norm_cast
    omega
  have hφ_sub : IsZeroMeanTorusSmooth d (l + m) φ := ⟨hφ.1.of_le hle_order, hφ.2⟩
  have h1 := torusHardyRellichConst_spec d (l + m + 1) (l + m) γ φ hφ
  have h2 := torusHardyRellichConst_spec d (l + m) l (γ - 1) φ hφ_sub
  have hexp1 : γ + (l + m) - (l + m + 1) = γ - 1 := by omega
  have hexp2 : γ - 1 + l - (l + m) = γ + l - (l + m + 1) := by omega
  rw [hexp1] at h1
  rw [hexp2] at h2
  have hC1_nn : 0 ≤ torusHardyRellichConst d (l + m + 1) (l + m) γ :=
    torusHardyRellichConst_nonneg _ _ _ _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 hC1_nn).trans h1

/-- **Multiplicative chaining inequality** (`Huang-Ye.tex` line 666):
for $d \ge 1$ and $m \le \gamma$,
$$\prod_{i=\ell}^{\ell+m-1} C_{d, i+1, i, \gamma - m + 1 + i - \ell} \le
C_{d, \ell+m, \ell, \gamma}.$$ -/
theorem torusHardyRellichConst_prod_le {d : ℕ} (hd : 1 ≤ d) (l m γ : ℕ) (hmγ : m ≤ γ) :
    (∏ i ∈ Finset.Ico l (l + m),
        torusHardyRellichConst d (i + 1) i (γ - m + 1 + i - l)) ≤
      torusHardyRellichConst d (l + m) l γ := by
  induction m generalizing γ with
  | zero =>
    simp [torusHardyRellichConst_self_ge_one hd l γ]
  | succ m ih =>
    have hadd : l + (m + 1) = l + m + 1 := by omega
    rw [hadd, Finset.prod_Ico_succ_top (by omega : l ≤ l + m)]
    have htop : γ - (m + 1) + 1 + (l + m) - l = γ := by omega
    have hsub :
        (∏ i ∈ Finset.Ico l (l + m),
            torusHardyRellichConst d (i + 1) i (γ - (m + 1) + 1 + i - l)) =
          ∏ i ∈ Finset.Ico l (l + m),
            torusHardyRellichConst d (i + 1) i ((γ - 1) - m + 1 + i - l) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      congr 1
      omega
    rw [htop, hsub]
    have hih := ih (γ - 1) (by omega)
    have hC1_nn : 0 ≤ torusHardyRellichConst d (l + m + 1) (l + m) γ :=
      torusHardyRellichConst_nonneg _ _ _ _
    calc
      (∏ i ∈ Finset.Ico l (l + m),
          torusHardyRellichConst d (i + 1) i ((γ - 1) - m + 1 + i - l)) *
          torusHardyRellichConst d (l + m + 1) (l + m) γ
        = torusHardyRellichConst d (l + m + 1) (l + m) γ *
            ∏ i ∈ Finset.Ico l (l + m),
              torusHardyRellichConst d (i + 1) i ((γ - 1) - m + 1 + i - l) := by ring
      _ ≤ torusHardyRellichConst d (l + m + 1) (l + m) γ *
            torusHardyRellichConst d (l + m) l (γ - 1) :=
          mul_le_mul_of_nonneg_left hih hC1_nn
      _ ≤ torusHardyRellichConst d (l + m + 1) l γ :=
          torusHardyRellichConst_chain_step hd l m γ hmγ

private lemma tendsto_finset_prod' {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {l : ι → ℝ} {F : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) F (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Quantitative asymptotic lower bound** (`\eqref{lower}`, `Huang-Ye.tex` lines 669–672):
for $\ell, m, \gamma \in \mathbb{N}$ with $m \le \gamma$, there exists a sequence
$L : \mathbb{N} \to \mathbb{R}$ with $L(d) \to 2^{-m}$ as $d \to \infty$ such that
$L(d) \le C_{d, \ell+m, \ell, \gamma} / d^m$ for all $d \ge 1$. -/
theorem torusHardyRellichConst_lower_bound (l m γ : ℕ) (hmγ : m ≤ γ) :
    ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) ∧
      ∀ d : ℕ, 1 ≤ d → L d ≤ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m := by
  let S : Finset ℕ := Finset.Ico l (l + m)
  have hfac : ∀ i : {i : ℕ // i ∈ S},
      ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧
        ∀ d : ℕ, 1 ≤ d →
          (1 / 2 : ℝ) * (1 - θ d) ≤
            torusHardyRellichConst d (i.1 + 1) i.1 (γ - m + 1 + i.1 - l) / (d : ℝ) := by
    intro i
    have hi := Finset.mem_Ico.mp i.2
    have hη : 1 ≤ γ - m + 1 + i.1 - l := by omega
    exact torusHardyRellichConst_succ_lower_bound i.1 (γ - m + 1 + i.1 - l) hη
  choose θ hθ_lim hθ_le using hfac
  have hN : ∀ i : {i : ℕ // i ∈ S}, ∃ N : ℕ, ∀ d : ℕ, N ≤ d → θ i d ≤ 1 := by
    intro i
    exact Filter.eventually_atTop.mp
      ((tendsto_order.1 (hθ_lim i)).2 1 (by norm_num)) |>.imp fun N hNd d hd ↦ (hNd d hd).le
  choose N hN_le using hN
  let D₀ : ℕ := 1 + S.attach.sup N
  let P : ℕ → ℝ := fun d ↦ ∏ i ∈ S.attach, ((1 / 2 : ℝ) * (1 - θ i d))
  let L : ℕ → ℝ := fun d ↦ if d < D₀ then 0 else P d
  refine ⟨L, ?_, fun d hd ↦ ?_⟩
  · have hP_lim : Tendsto P atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
      have hterm_lim : ∀ i ∈ S.attach,
          Tendsto (fun d ↦ (1 / 2 : ℝ) * (1 - θ i d)) atTop (𝓝 (2 : ℝ)⁻¹) := fun i _ ↦ by
        have h1 : Tendsto (fun d ↦ (1 / 2 : ℝ) * (1 - θ i d)) atTop
            (𝓝 ((1 / 2 : ℝ) * (1 - 0))) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hθ_lim i)).const_mul (1 / 2 : ℝ)
        simpa using h1
      have hprod := tendsto_finset_prod' S.attach hterm_lim
      have hcard : S.attach.card = m := by
        rw [Finset.card_attach]
        dsimp only [S]
        rw [Nat.card_Ico]
        omega
      simpa [P, Finset.prod_const, hcard] using hprod
    refine hP_lim.congr' ?_
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici D₀, mem_atTop D₀, fun d hd_mem ↦ ?_⟩
    have hnot : ¬ d < D₀ := not_lt.mpr (Set.mem_Ici.mp hd_mem)
    simp [L, hnot]
  · by_cases hd_lt : d < D₀
    · simp only [L, hd_lt, ↓reduceIte]
      exact div_nonneg (torusHardyRellichConst_nonneg _ _ _ _) (pow_nonneg (Nat.cast_nonneg d) m)
    · have hd_ge : D₀ ≤ d := not_lt.mp hd_lt
      have hL_eq : L d = P d := by simp [L, hd_lt]
      rw [hL_eq]
      have hprod_le :
          P d ≤
            ∏ i ∈ S.attach,
              (torusHardyRellichConst d (i.1 + 1) i.1 (γ - m + 1 + i.1 - l) / (d : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ hθ_le i d hd)
        have hNi : N i ≤ d :=
          le_trans (Finset.le_sup (Finset.mem_attach S i)) (by dsimp only [D₀] at hd_ge; omega)
        have hθ1 : θ i d ≤ 1 := hN_le i d hNi
        linarith
      have hprod_eq :
          (∏ i ∈ S.attach,
              (torusHardyRellichConst d (i.1 + 1) i.1 (γ - m + 1 + i.1 - l) / (d : ℝ))) =
            (∏ i ∈ S, torusHardyRellichConst d (i + 1) i (γ - m + 1 + i - l)) / (d : ℝ) ^ m := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_attach]
        have hcard : S.card = m := by
          dsimp only [S]
          rw [Nat.card_Ico]
          omega
        rw [hcard, Finset.prod_attach S
          (fun i ↦ torusHardyRellichConst d (i + 1) i (γ - m + 1 + i - l))]
      have hd_pow_nn : 0 ≤ (d : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg d) m
      calc
        P d ≤ (∏ i ∈ S, torusHardyRellichConst d (i + 1) i (γ - m + 1 + i - l)) / (d : ℝ) ^ m :=
            hprod_le.trans_eq hprod_eq
        _ ≤ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m :=
            div_le_div_of_nonneg_right (torusHardyRellichConst_prod_le hd l m γ hmγ) hd_pow_nn

/-- **`liminf` formulation of the multi-step lower bound** (`\eqref{lower}`, `Huang-Ye.tex`
line 671): for $\ell, m, \gamma \in \mathbb{N}$ with $m \le \gamma$,
$2^{-m} \le \liminf_{d \to \infty} C_{d, \ell+m, \ell, \gamma} / d^m$. -/
theorem le_liminf_torusHardyRellichConst_div_pow (l m γ : ℕ) (hmγ : m ≤ γ) :
    (2 : ℝ)⁻¹ ^ m ≤
      Filter.liminf (fun d : ℕ ↦ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m) atTop := by
  obtain ⟨L, hL_lim, hL_le⟩ := torusHardyRellichConst_lower_bound l m γ hmγ
  obtain ⟨U, hU_lim, hU_ge⟩ := torusHardyRellichConst_upper_bound l m γ hmγ
  have hU_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun d : ℕ ↦ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m) := by
    obtain ⟨B, hB⟩ := hU_lim.isBoundedUnder_le
    rw [Filter.eventually_map] at hB
    refine ⟨B, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hB, eventually_ge_atTop 1] with d hdB hd1
    exact (hU_ge d hd1).trans hdB
  have hle : ∀ᶠ d in atTop, L d ≤ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    exact hL_le d hd1
  calc
    (2 : ℝ)⁻¹ ^ m = Filter.liminf L atTop := hL_lim.liminf_eq.symm
    _ ≤ Filter.liminf (fun d : ℕ ↦ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m) atTop :=
        Filter.liminf_le_liminf hle hL_lim.isBoundedUnder_ge hU_bdd.isCobounded_flip

/-- **`limsup` formulation of the upper bound** (`\eqref{upper}`, `Huang-Ye.tex` line 710):
for $\ell, m, \gamma \in \mathbb{N}$ with $m \le \gamma$,
$\limsup_{d \to \infty} C_{d, \ell + m, \ell, \gamma} / d^m \le 2^{-m}$. -/
theorem limsup_torusHardyRellichConst_div_pow_le (l m γ : ℕ) (hmγ : m ≤ γ) :
    Filter.limsup (fun d : ℕ ↦ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m) atTop ≤
      (2 : ℝ)⁻¹ ^ m := by
  obtain ⟨U, hU_lim, hU_ge⟩ := torusHardyRellichConst_upper_bound l m γ hmγ
  have hf_bdd : atTop.IsBoundedUnder (· ≥ ·)
      (fun d : ℕ ↦ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m) := by
    refine ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun d ↦ ?_)⟩
    exact div_nonneg (torusHardyRellichConst_nonneg _ _ _ _) (pow_nonneg (Nat.cast_nonneg d) m)
  have hle : ∀ᶠ d in atTop, torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m ≤ U d := by
    filter_upwards [eventually_ge_atTop 1] with d hd1
    exact hU_ge d hd1
  calc
    Filter.limsup (fun d : ℕ ↦ torusHardyRellichConst d (l + m) l γ / (d : ℝ) ^ m) atTop
      ≤ Filter.limsup U atTop :=
        Filter.limsup_le_limsup hle hf_bdd.isCobounded_flip hU_lim.isBoundedUnder_le
    _ = (2 : ℝ)⁻¹ ^ m := hU_lim.limsup_eq

end MultiStepLowerBound

/-! ### Theorem 1.3 (`\label{th3}`, `\eqref{mainc}`) -/

section MainTorusTheorem

/-- **Theorem 1.3** (`\label{th3}`, `\eqref{mainc}`, `Huang-Ye.tex` lines 227–236):
for nonnegative integers $\ell, k, \gamma$ with $0 < k - \ell \le \gamma$,
$$\lim_{d \to \infty} \frac{C_{d, k, \ell, \gamma}}{d^{k - \ell}} = 2^{\ell - k}.$$ -/
theorem tendsto_torusHardyRellichConst_div_pow (l k γ : ℕ)
    (hlk : 0 < k - l) (hkγ : k - l ≤ γ) :
    Tendsto (fun d : ℕ ↦ torusHardyRellichConst d k l γ / (d : ℝ) ^ (k - l))
      atTop (𝓝 ((2 : ℝ) ^ ((l : ℤ) - (k : ℤ)))) := by
  have hlt : l < k := Nat.lt_of_sub_pos hlk
  let m : ℕ := k - l
  have hk_eq : l + m = k := Nat.add_sub_of_le hlt.le
  obtain ⟨L, hL_lim, hL_le⟩ := torusHardyRellichConst_lower_bound l m γ hkγ
  obtain ⟨U, hU_lim, hU_ge⟩ := torusHardyRellichConst_upper_bound l m γ hkγ
  have hpow_eq : (2 : ℝ)⁻¹ ^ m = (2 : ℝ) ^ ((l : ℤ) - (k : ℤ)) := by
    have hz : (l : ℤ) - (k : ℤ) = -(m : ℤ) := by
      dsimp only [m]
      omega
    rw [hz, zpow_neg, zpow_natCast, inv_pow]
  rw [hpow_eq] at hL_lim hU_lim
  have hL_le' : ∀ d : ℕ, 1 ≤ d → L d ≤ torusHardyRellichConst d k l γ / (d : ℝ) ^ (k - l) := by
    intro d hd
    simpa only [m, hk_eq] using hL_le d hd
  have hU_ge' : ∀ d : ℕ, 1 ≤ d → torusHardyRellichConst d k l γ / (d : ℝ) ^ (k - l) ≤ U d := by
    intro d hd
    simpa only [m, hk_eq] using hU_ge d hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd1
    exact hL_le' d hd1
  · filter_upwards [eventually_ge_atTop 1] with d hd1
    exact hU_ge' d hd1

end MainTorusTheorem

end Papers.arxiv_2607_23057
