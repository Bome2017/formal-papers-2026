module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounded Alternating-Sign Derivative Cascade on $[0, \infty)$

Formalizes the elementary real-analysis cascade (`lem:bounded`, Section 5) showing that if a
bounded $C^n([0, \infty))$ function $h$ satisfies $(-1)^{n-1} h^{(n)}(t) \ge 0$ for all
$t \ge 0$, then $(-1)^{k-1} h^{(k)}(t) \ge 0$ for every $1 \le k \le n$ and $t \ge 0$, together
with the interior strict-violation helper used in Corollary 5.2 (`cor:higher`).

## Main declarations

- `tendsto_atBot_of_iteratedDerivWithin_le`: if $g \in C^m([0, \infty))$ ($m \ge 1$) satisfies
  $g^{[m]}(t) \le -c < 0$ for all $t \ge t_0 \ge 0$, then $g(t) \to -\infty$ as $t \to \infty$.
- `iteratedDerivWithin_alternating_nonneg_of_bounded`: Lemma 5.1 (`lem:bounded`), downward
  alternating-sign propagation from order $n$ to all $1 \le k \le n$ for bounded $C^n$ functions
  on $[0, \infty)$.
- `exists_pos_iteratedDerivWithin_alternating_neg_of_bounded` and
  `exists_pos_iteratedDeriv_alternating_neg_of_bounded`: if $h \in C^n([0, \infty))$ ($n \ge 2$)
  is bounded and $h^{[2]}(0) > 0$, then $(-1)^{n-1} h^{(n)}(t) < 0$ at some $t > 0$.

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): Section 5, Lemma 5.1
  (`lem:bounded`, lines 575–596) and the sign-violation step in Corollary 5.2 (`cor:higher`,
  lines 625–630).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2609_06290

/-! ### 1. Divergence from a uniformly negative higher derivative on a half-line -/

private theorem antitoneOn_add_const_mul_of_derivWithin_le
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Set.Ici 0)) {t₀ c : ℝ} (ht₀ : 0 ≤ t₀)
    (hderiv : ∀ t ≥ t₀, derivWithin g (Set.Ici 0) t ≤ -c) :
    AntitoneOn (fun t ↦ g t + c * t) (Set.Ici t₀) := by
  have hsub : Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.mpr ht₀
  have hcont : ContinuousOn (fun t ↦ g t + c * t) (Set.Ici t₀) :=
    (hg.continuousOn.mono hsub).add (continuous_const.mul continuous_id).continuousOn
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (f' := fun x ↦ derivWithin g (Set.Ici 0) x + c) hcont ?_ fun x hx ↦ ?_
  · intro x hx
    have hx0 : x ∈ Set.Ici (0 : ℝ) := hsub (interior_subset hx)
    have hgx : HasDerivWithinAt g (derivWithin g (Set.Ici 0) x) (Set.Ici 0) x :=
      (hg.differentiableOn one_ne_zero x hx0).hasDerivWithinAt
    have hgx' : HasDerivWithinAt g (derivWithin g (Set.Ici 0) x) (interior (Set.Ici t₀)) x :=
      hgx.mono (interior_subset.trans hsub)
    have hcx : HasDerivWithinAt (fun t : ℝ ↦ c * t) c (interior (Set.Ici t₀)) x := by
      simpa using (hasDerivWithinAt_id x (interior (Set.Ici t₀))).const_mul c
    exact hgx'.add hcx
  · have hx_le : derivWithin g (Set.Ici 0) x ≤ -c := hderiv x (interior_subset hx)
    linarith

private theorem tendsto_atBot_of_derivWithin_le
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Set.Ici 0)) {t₀ c : ℝ} (ht₀ : 0 ≤ t₀) (hc : 0 < c)
    (hderiv : ∀ t ≥ t₀, derivWithin g (Set.Ici 0) t ≤ -c) :
    Tendsto g atTop atBot := by
  have hant := antitoneOn_add_const_mul_of_derivWithin_le hg ht₀ hderiv
  have hle : ∀ᶠ t in atTop, g t ≤ g t₀ + c * t₀ - c * t := by
    refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
    have h := hant self_mem_Ici ht ht
    dsimp only at h
    linarith
  refine tendsto_atBot_mono' atTop hle ?_
  have hmul : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop (g t₀ + c * t₀)
    (tendsto_neg_atTop_atBot.comp hmul)

/-- If $g \in C^m([0, \infty))$ with $m \ge 1$ satisfies
$\mathrm{iteratedDerivWithin}\ m\ g\ [0, \infty)\ t \le -c$ for some $c > 0$ and all
$t \ge t_0 \ge 0$, then $g(t) \to -\infty$ as $t \to \infty$. -/
theorem tendsto_atBot_of_iteratedDerivWithin_le :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {g : ℝ → ℝ}, ContDiffOn ℝ m g (Set.Ici 0) →
      ∀ {t₀ c : ℝ}, 0 ≤ t₀ → 0 < c →
      (∀ t ≥ t₀, iteratedDerivWithin m g (Set.Ici 0) t ≤ -c) →
      Tendsto g atTop atBot
  | 0, hm, _, _, _, _, _, _, _ => absurd hm (by decide)
  | 1, _, g, hg, t₀, c, ht₀, hc, hderiv => by
    refine tendsto_atBot_of_derivWithin_le hg ht₀ hc fun t ht ↦ ?_
    simpa [iteratedDerivWithin_one] using hderiv t ht
  | m + 2, _, g, hg, t₀, c, ht₀, hc, hderiv => by
    let g' : ℝ → ℝ := derivWithin g (Set.Ici 0)
    have hm_le : ((m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by
      norm_cast
    have hg' : ContDiffOn ℝ (m + 1) g' (Set.Ici 0) :=
      hg.derivWithin (uniqueDiffOn_Ici 0) hm_le
    have hg'_tendsto : Tendsto g' atTop atBot := by
      refine tendsto_atBot_of_iteratedDerivWithin_le (Nat.le_add_left 1 m) hg' ht₀ hc fun t ht ↦ ?_
      have heq : iteratedDerivWithin (m + 1) g' (Set.Ici 0) t =
          iteratedDerivWithin (m + 2) g (Set.Ici 0) t :=
        congrFun (iteratedDerivWithin_succ' (n := m + 1) (f := g) (s := Set.Ici 0)).symm t
      rw [heq]
      exact hderiv t ht
    obtain ⟨a, ha⟩ := eventually_atTop.mp (tendsto_atBot.mp hg'_tendsto (-1))
    have h1_le : ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_add_left 1 (m + 1)
    have hg1 : ContDiffOn ℝ 1 g (Set.Ici 0) := hg.of_le h1_le
    refine tendsto_atBot_of_derivWithin_le hg1 (le_trans ht₀ (le_max_left t₀ a)) zero_lt_one ?_
    intro t ht
    exact ha t (le_trans (le_max_right t₀ a) ht)

/-! ### 2. Downward propagation and Lemma 5.1 (`lem:bounded`) -/

private theorem iteratedDerivWithin_alternating_nonneg_step
    {h : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hh : ContDiffOn ℝ k h (Set.Ici 0))
    (hbound : ∃ M : ℝ, ∀ t ≥ 0, |h t| ≤ M)
    (hsign : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (k - 1) * iteratedDerivWithin k h (Set.Ici 0) t) :
    ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (k - 2) * iteratedDerivWithin (k - 1) h (Set.Ici 0) t := by
  let F : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (k - 2) * iteratedDerivWithin (k - 1) h (Set.Ici 0) t
  have hk_eq : k = (k - 1) + 1 := by omega
  have hcont_sub : ContinuousOn (iteratedDerivWithin (k - 1) h (Set.Ici 0)) (Set.Ici 0) :=
    hh.continuousOn_iteratedDerivWithin
      (by exact_mod_cast (by omega : k - 1 ≤ k)) (uniqueDiffOn_Ici 0)
  have hcont_F : ContinuousOn F (Set.Ici 0) := continuousOn_const.mul hcont_sub
  have hant : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun x ↦ (-1 : ℝ) ^ (k - 2) * iteratedDerivWithin k h (Set.Ici 0) x)
      hcont_F ?_ fun x hx ↦ ?_
    · intro x hx
      have hx0 : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      have hdiff : DifferentiableWithinAt ℝ
          (iteratedDerivWithin (k - 1) h (Set.Ici 0)) (Set.Ici 0) x :=
        hh.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast (by omega : k - 1 < k)) (uniqueDiffOn_Ici 0) x hx0
      have hderiv : HasDerivWithinAt (iteratedDerivWithin (k - 1) h (Set.Ici 0))
          (iteratedDerivWithin k h (Set.Ici 0) x) (Set.Ici 0) x := by
        have h1 := hdiff.hasDerivWithinAt
        rwa [← iteratedDerivWithin_succ, ← hk_eq] at h1
      exact (hderiv.mono interior_subset).const_mul ((-1 : ℝ) ^ (k - 2))
    · have hx0 : (0 : ℝ) ≤ x := interior_subset hx
      have hpow : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ (k - 2)) := by
        have hk1 : k - 1 = (k - 2) + 1 := by omega
        rw [hk1, pow_succ]
        ring
      have hs := hsign x hx0
      rw [hpow] at hs
      linarith
  intro t₀ ht₀
  by_contra hlt
  push Not at hlt
  set c : ℝ := -F t₀
  have hc : 0 < c := neg_pos.mpr hlt
  let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (k - 2) * h t
  have hkm_le : ((k - 1 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_le k 1
  have hg : ContDiffOn ℝ (k - 1) g (Set.Ici 0) :=
    (hh.of_le hkm_le).const_smul ((-1 : ℝ) ^ (k - 2))
  have hg_tendsto : Tendsto g atTop atBot := by
    refine tendsto_atBot_of_iteratedDerivWithin_le (by omega) hg ht₀ hc fun t ht ↦ ?_
    have ht0 : t ∈ Set.Ici (0 : ℝ) := le_trans ht₀ ht
    have hwithin : ContDiffWithinAt ℝ (↑(k - 1)) h (Set.Ici 0) t :=
      (hh.of_le hkm_le).contDiffWithinAt ht0
    have hmul : iteratedDerivWithin (k - 1) g (Set.Ici 0) t = F t :=
      iteratedDerivWithin_const_mul ht0 (uniqueDiffOn_Ici 0) ((-1 : ℝ) ^ (k - 2)) hwithin
    rw [hmul]
    have hle : F t ≤ F t₀ := hant ht₀ ht0 ht
    linarith
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨t, ht⟩ := eventually_atTop.mp (tendsto_atBot.mp hg_tendsto (-M - 1))
  set T : ℝ := max t 0
  have hT0 : 0 ≤ T := le_max_right t 0
  have hTt : t ≤ T := le_max_left t 0
  have hgT : g T ≤ -M - 1 := ht T hTt
  have habs : |g T| ≤ M := by
    dsimp only [g]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hM T hT0
  linarith [neg_le_of_abs_le habs]

private theorem iteratedDerivWithin_alternating_nonneg_desc
    {h : ℝ → ℝ} {n : ℕ}
    (hh : ContDiffOn ℝ n h (Set.Ici 0))
    (hbound : ∃ M : ℝ, ∀ t ≥ 0, |h t| ≤ M)
    (hsign : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (n - 1) * iteratedDerivWithin n h (Set.Ici 0) t) :
    ∀ d k : ℕ, 1 ≤ k → k + d = n → ∀ t ≥ 0,
      0 ≤ (-1 : ℝ) ^ (k - 1) * iteratedDerivWithin k h (Set.Ici 0) t
  | 0, k, _, hkn, t, ht => by
    subst hkn
    exact hsign t ht
  | d + 1, k, hk, hkn, t, ht => by
    have ih : ∀ s ≥ 0,
        0 ≤ (-1 : ℝ) ^ ((k + 1) - 1) * iteratedDerivWithin (k + 1) h (Set.Ici 0) s :=
      iteratedDerivWithin_alternating_nonneg_desc hh hbound hsign d (k + 1)
        (by omega) (by omega)
    have hstep := iteratedDerivWithin_alternating_nonneg_step (by omega)
      (hh.of_le (by exact_mod_cast (by omega : k + 1 ≤ n))) hbound ih t ht
    have hk1 : (k + 1) - 2 = k - 1 := by omega
    have hk2 : (k + 1) - 1 = k := by omega
    rwa [hk1, hk2] at hstep

/-- **Lemma 5.1 (`lem:bounded`)**: If $n \ge 1$ and $h \in C^n([0, \infty))$ is bounded on
$[0, \infty)$ and satisfies $(-1)^{n-1} h^{(n)}(t) \ge 0$ for all $t \ge 0$, then
$(-1)^{k-1} h^{(k)}(t) \ge 0$ for every $1 \le k \le n$ and every $t \ge 0$. -/
theorem iteratedDerivWithin_alternating_nonneg_of_bounded
    {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiffOn ℝ n h (Set.Ici 0))
    (hbound : ∃ M : ℝ, ∀ t ≥ 0, |h t| ≤ M)
    (hsign : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (n - 1) * iteratedDerivWithin n h (Set.Ici 0) t) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ t ≥ 0,
      0 ≤ (-1 : ℝ) ^ (k - 1) * iteratedDerivWithin k h (Set.Ici 0) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro k hk1 hkn t ht
  exact iteratedDerivWithin_alternating_nonneg_desc hh hbound hsign (m + 1 - k) k hk1
    (Nat.add_sub_of_le hkn) t ht

/-! ### 3. Interior strict-violation helper for Corollary 5.2 (`cor:higher`) -/

/-- On the open half-line $(0, \infty)$, `iteratedDerivWithin n h (Set.Ici 0)` agrees with the
unrestricted `iteratedDeriv n h` for any $C^n([0, \infty))$ function $h$. -/
theorem iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos
    {h : ℝ → ℝ} {n : ℕ} (hh : ContDiffOn ℝ n h (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    iteratedDerivWithin n h (Set.Ici 0) t = iteratedDeriv n h t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hh.contDiffAt (Ici_mem_nhds ht)) ht.le

/-- If $n \ge 2$, $h \in C^n([0, \infty))$ is bounded on $[0, \infty)$, and $h^{[2]}(0) > 0$,
then there exists $t > 0$ such that $(-1)^{n-1} h^{[n]}(t) < 0$. -/
theorem exists_pos_iteratedDerivWithin_alternating_neg_of_bounded
    {h : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hh : ContDiffOn ℝ n h (Set.Ici 0))
    (hbound : ∃ M : ℝ, ∀ t ≥ 0, |h t| ≤ M)
    (h2 : 0 < iteratedDerivWithin 2 h (Set.Ici 0) 0) :
    ∃ t > 0, (-1 : ℝ) ^ (n - 1) * iteratedDerivWithin n h (Set.Ici 0) t < 0 := by
  by_contra hno
  push Not at hno
  let φ : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (n - 1) * iteratedDerivWithin n h (Set.Ici 0) t
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    continuousOn_const.mul (hh.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0))
  have htend : Tendsto φ (𝓝[Set.Ioi 0] 0) (𝓝 (φ 0)) :=
    (hcont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hev : ∀ᶠ t in 𝓝[Set.Ioi 0] 0, 0 ≤ φ t :=
    eventually_nhdsWithin_of_forall fun t ht ↦ hno t ht
  have hφ0 : 0 ≤ φ 0 := ge_of_tendsto htend hev
  have hall : ∀ t ≥ 0, 0 ≤ φ t := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h0 ↦ h0 ▸ hφ0) (hno t)
  have h2le := iteratedDerivWithin_alternating_nonneg_of_bounded (by omega) hh hbound hall
    2 one_le_two hn 0 le_rfl
  simp only [Nat.add_one_sub_one, pow_one, neg_mul, one_mul, Left.nonneg_neg_iff] at h2le
  linarith

/-- Corollary 5.2 helper in terms of unrestricted `iteratedDeriv`: if $n \ge 2$,
$h \in C^n([0, \infty))$ is bounded on $[0, \infty)$, and $h^{[2]}(0) > 0$, then there exists
$t > 0$ such that $(-1)^{n-1} h^{(n)}(t) < 0$. -/
theorem exists_pos_iteratedDeriv_alternating_neg_of_bounded
    {h : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hh : ContDiffOn ℝ n h (Set.Ici 0))
    (hbound : ∃ M : ℝ, ∀ t ≥ 0, |h t| ≤ M)
    (h2 : 0 < iteratedDerivWithin 2 h (Set.Ici 0) 0) :
    ∃ t > 0, (-1 : ℝ) ^ (n - 1) * iteratedDeriv n h t < 0 := by
  obtain ⟨t, ht, hneg⟩ :=
    exists_pos_iteratedDerivWithin_alternating_neg_of_bounded hn hh hbound h2
  refine ⟨t, ht, ?_⟩
  rwa [← iteratedDerivWithin_Ici_eq_iteratedDeriv_of_pos hh ht]

end Papers.arxiv_2609_06290
