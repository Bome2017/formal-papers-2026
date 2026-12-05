module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "A Constructive Version
   of Ekeland's Variational Principle", arXiv:2606.10339, https://arxiv.org/abs/2606.10339.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2606_10339.Sections

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Constructive Ekeland Variational Principle and Approximate Minima

Main theorem and corollary from Section 2 of Douglas S. Bridges, *A Constructive Version of
Ekeland's Variational Principle* (`arXiv:2606.10339`), proving the constructive Ekeland
variational principle on a locally compact metric space via an inductive descending sequence of
compact lower sections of metric-perturbed functions $g_n(x) = f(x) + c\rho(x, x_n)$, together
with its approximate-minimum corollary.

## Main declarations

- `Papers.arxiv_2606_10339.theorem_ekeland`: constructive Ekeland variational principle on a
  locally compact metric space.
- `Papers.arxiv_2606_10339.corollary_ekecor`: approximate-minimum corollary with parameter
  $\sqrt{\varepsilon}$.
- `Papers.arxiv_2606_10339.corollary_ekecor_param`: two-parameter approximate-minimum corollary
  with radius $\lambda > 0$ and slope $\varepsilon / \lambda$.

## Source correspondence

- Theorem `\label{Ekeland}` (`ArXiv_EKELAND_100626.tex`, lines 504–649).
- Corollary `\label{Ekecor}` (`ArXiv_EKELAND_100626.tex`, lines 662–683).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10339

open Filter Topology

universe u

section InductiveConstruction

variable {X : Type u} [MetricSpace X]

private structure EkelandState (X : Type u) where
  lam : ℕ
  pt : X
  eps : ℝ
  set : Set X

private def perturbFn (f : X → ℝ) (c : ℝ) (y : X) (x : X) : ℝ :=
  f x + c * dist x y

private lemma hasRealInfimum_perturbFn {f : X → ℝ} (hinf : HasRealInfimum (Set.range f))
    {c : ℝ} (hc : 0 < c) (y : X) :
    HasRealInfimum (Set.range (perturbFn f c y)) :=
  hasRealInfimum_add_mul_dist hinf y hc

private lemma exists_step_eps {f : X → ℝ}
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {y : X} (hfy : 0 < f y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < min ε (f y) / 2 ∧
      f y - δ ≠ sInf (Set.range (perturbFn f c y)) := by
  have _ := hc
  let b := min ε (f y)
  have hb : 0 < b := lt_min hε hfy
  let d₁ := b / 4
  let d₂ := b / 8
  by_cases h1 : f y - d₁ = sInf (Set.range (perturbFn f c y))
  · refine ⟨d₂, by dsimp only [d₂]; positivity, ?_, ?_⟩
    · dsimp only [d₂, b]
      linarith
    · intro h2
      dsimp only [d₁, d₂] at h1 h2
      linarith
  · refine ⟨d₁, by dsimp only [d₁]; positivity, ?_, h1⟩
    dsimp only [d₁, b]
    linarith

private def StateInv (f : X → ℝ) (c ε : ℝ) (s : EkelandState X) : Prop :=
  (s.lam = 0 ∨ s.lam = 1) ∧
  IsBishopCompact s.set ∧
  0 < s.eps ∧
  s.eps < ε / 2 ∧
  (s.lam = 0 → s.set = lowerSection (perturbFn f c s.pt) (f s.pt - s.eps)) ∧
  (s.lam = 1 → s.set = {s.pt} ∧
    ∀ x : X, x ≠ s.pt → f s.pt < f x + c * dist s.pt x + ε)

private noncomputable def mkStateFromPoint
    (f : X → ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (y : X) : EkelandState X := by
  classical
  exact if hfy : 0 < f y then
    let δ := Classical.choose (exists_step_eps (f := f) hc hε hfy)
    if sInf (Set.range (perturbFn f c y)) < f y - δ then
      ⟨0, y, δ, lowerSection (perturbFn f c y) (f y - δ)⟩
    else
      ⟨1, y, δ, {y}⟩
  else
    ⟨1, y, ε / 4, {y}⟩

private lemma mkStateFromPoint_spec [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (y : X) :
    let s := mkStateFromPoint f hc hε y
    StateInv f c ε s ∧ s.pt = y := by
  classical
  dsimp only [mkStateFromPoint]
  split_ifs with hfy hlt
  · set δ := Classical.choose (exists_step_eps (f := f) hc hε hfy)
    obtain ⟨hδpos, hδlt, _⟩ :
        0 < δ ∧ δ < min ε (f y) / 2 ∧ f y - δ ≠ sInf (Set.range (perturbFn f c y)) :=
      Classical.choose_spec (exists_step_eps (f := f) hc hε hfy)
    have hδhalf : δ < ε / 2 :=
      lt_of_lt_of_le hδlt (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
    have hcomp : IsBishopCompact (lowerSection (perturbFn f c y) (f y - δ)) :=
      isBishopCompact_lowerSection_add_mul_dist hf hinf y hc hlt
    refine ⟨⟨Or.inl rfl, hcomp, hδpos, hδhalf, fun _ ↦ rfl, fun h ↦ by simp at h⟩, rfl⟩
  · set δ := Classical.choose (exists_step_eps (f := f) hc hε hfy)
    obtain ⟨hδpos, hδlt, hδne⟩ :
        0 < δ ∧ δ < min ε (f y) / 2 ∧ f y - δ ≠ sInf (Set.range (perturbFn f c y)) :=
      Classical.choose_spec (exists_step_eps (f := f) hc hε hfy)
    have hδhalf : δ < ε / 2 :=
      lt_of_lt_of_le hδlt (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
    have hgt : f y - δ < sInf (Set.range (perturbFn f c y)) :=
      lt_of_le_of_ne (le_of_not_gt hlt) hδne
    have hcomp : IsBishopCompact ({y} : Set X) :=
      isBishopCompact_iff.mpr ⟨Set.singleton_nonempty y, isCompact_singleton⟩
    refine ⟨⟨Or.inr rfl, hcomp, hδpos, hδhalf,
      fun h ↦ by simp at h, fun _ ↦ ⟨rfl, fun x _ ↦ ?_⟩⟩, rfl⟩
    have hle : sInf (Set.range (perturbFn f c y)) ≤ perturbFn f c y x :=
      csInf_le (hasRealInfimum_iff.mp (hasRealInfimum_perturbFn hinf hc y)).2 ⟨x, rfl⟩
    dsimp only [perturbFn] at hle
    rw [dist_comm] at hle
    linarith
  · have hfy0 : f y = 0 := le_antisymm (le_of_not_gt hfy) (hf0 y)
    have hcomp : IsBishopCompact ({y} : Set X) :=
      isBishopCompact_iff.mpr ⟨Set.singleton_nonempty y, isCompact_singleton⟩
    refine ⟨⟨Or.inr rfl, hcomp, by linarith, by linarith,
      fun h ↦ by simp at h, fun _ ↦ ⟨rfl, fun x hxy ↦ ?_⟩⟩, rfl⟩
    have hdist : 0 < c * dist y x := mul_pos hc (dist_pos.mpr hxy.symm)
    have hfx : 0 ≤ f x := hf0 x
    linarith

private lemma exists_next_point
    {f : X → ℝ} (hf : Continuous f) {c ε : ℝ}
    {s : EkelandState X} (hs : StateInv f c ε s) (n : ℕ) :
    ∃ y ∈ s.set, f y < sInf (f '' s.set) + (1 / 2 : ℝ) ^ (n + 1) := by
  obtain ⟨_, hcomp, _, _, _, _⟩ := hs
  obtain ⟨hne, hK⟩ := isBishopCompact_iff.mp hcomp
  have himg_ne : (f '' s.set).Nonempty := hne.image f
  have himg_bdd : BddBelow (f '' s.set) := (hK.image hf).bddBelow
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  obtain ⟨_, ⟨y, hy, rfl⟩, hylt⟩ := exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right _ hpos)
  exact ⟨y, hy, hylt⟩

private noncomputable def stepState
    {f : X → ℝ} (hf : Continuous f) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (n : ℕ) (s : EkelandState X) : EkelandState X := by
  classical
  exact if hs : StateInv f c ε s ∧ s.lam = 0 then
    let y := Classical.choose (exists_next_point hf hs.1 n)
    mkStateFromPoint f hc hε y
  else
    ⟨1, s.pt, s.eps, {s.pt}⟩

private lemma stepState_spec [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (n : ℕ) {s : EkelandState X} (hs : StateInv f c ε s) :
    let s' := stepState hf hc hε n s
    StateInv f c ε s' ∧
    s'.set ⊆ s.set ∧
    s.lam ≤ s'.lam ∧
    (s.lam = 1 → s' = ⟨1, s.pt, s.eps, {s.pt}⟩) ∧
    (s.lam = 0 → f s'.pt < sInf (f '' s.set) + (1 / 2 : ℝ) ^ (n + 1)) ∧
    (s.lam = 0 → s'.pt ∈ s.set) := by
  classical
  dsimp only [stepState]
  split_ifs with hcond
  · obtain ⟨_, hlam0⟩ := hcond
    set y := Classical.choose (exists_next_point hf hs n)
    obtain ⟨hy_mem, hy_lt⟩ :
        y ∈ s.set ∧ f y < sInf (f '' s.set) + (1 / 2 : ℝ) ^ (n + 1) :=
      Classical.choose_spec (exists_next_point hf hs n)
    set s' := mkStateFromPoint f hc hε y
    obtain ⟨hs'_inv, hs'_pt⟩ : StateInv f c ε s' ∧ s'.pt = y :=
      mkStateFromPoint_spec hf hf0 hinf hc hε y
    refine ⟨hs'_inv, ?_, by omega, fun h1 ↦ by omega, fun _ ↦ by rwa [hs'_pt],
      fun _ ↦ by rwa [hs'_pt]⟩
    have hset_s : s.set = lowerSection (perturbFn f c s.pt) (f s.pt - s.eps) :=
      hs.2.2.2.2.1 hlam0
    have hy_ineq : f y + c * dist y s.pt ≤ f s.pt - s.eps := by
      have hm : y ∈ lowerSection (perturbFn f c s.pt) (f s.pt - s.eps) := hset_s ▸ hy_mem
      exact mem_lowerSection_iff.mp hm
    rcases hs'_inv.1 with hlam'0 | hlam'1
    · have hset_s' : s'.set = lowerSection (perturbFn f c s'.pt) (f s'.pt - s'.eps) :=
        hs'_inv.2.2.2.2.1 hlam'0
      rw [hset_s', hs'_pt, hset_s]
      intro x hx
      rw [mem_lowerSection_iff] at hx ⊢
      dsimp only [perturbFn] at hx ⊢
      have htri : c * dist x s.pt ≤ c * dist x y + c * dist y s.pt := by
        have h := dist_triangle x y s.pt
        nlinarith [le_of_lt hc]
      have hs'_eps : 0 < s'.eps := hs'_inv.2.2.1
      linarith
    · rw [(hs'_inv.2.2.2.2.2 hlam'1).1, hs'_pt]
      exact Set.singleton_subset_iff.mpr hy_mem
  · have hlam1 : s.lam = 1 := by
      rcases hs.1 with h0 | h1
      · exact False.elim (hcond ⟨hs, h0⟩)
      · exact h1
    obtain ⟨hset1, hmin1⟩ := hs.2.2.2.2.2 hlam1
    have hs'_inv : StateInv f c ε ⟨1, s.pt, s.eps, {s.pt}⟩ := by
      refine ⟨Or.inr rfl, ?_, hs.2.2.1, hs.2.2.2.1,
        fun h ↦ by simp at h, fun _ ↦ ⟨rfl, hmin1⟩⟩
      exact isBishopCompact_iff.mpr ⟨Set.singleton_nonempty s.pt, isCompact_singleton⟩
    refine ⟨hs'_inv, ?_, by dsimp only; omega, fun _ ↦ rfl, fun h0 ↦ by omega, fun h0 ↦ by omega⟩
    rw [hset1]

private noncomputable def ekelandSeq
    {f : X → ℝ} (hf : Continuous f) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) : ℕ → EkelandState X
  | 0 => mkStateFromPoint f hc hε x₀
  | n + 1 => stepState hf hc hε n (ekelandSeq hf hc hε x₀ n)

private lemma ekelandSeq_inv [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) (n : ℕ) :
    StateInv f c ε (ekelandSeq hf hc hε x₀ n) := by
  induction n with
  | zero => exact (mkStateFromPoint_spec hf hf0 hinf hc hε x₀).1
  | succ n ih => exact (stepState_spec hf hf0 hinf hc hε n ih).1

private lemma ekelandSeq_antitone [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) :
    Antitone (fun n : ℕ ↦ (ekelandSeq hf hc hε x₀ n).set) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact (stepState_spec hf hf0 hinf hc hε n (ekelandSeq_inv hf hf0 hinf hc hε x₀ n)).2.1

private lemma ekelandSeq_lam_mono [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) :
    Monotone (fun n : ℕ ↦ (ekelandSeq hf hc hε x₀ n).lam) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  exact (stepState_spec hf hf0 hinf hc hε n (ekelandSeq_inv hf hf0 hinf hc hε x₀ n)).2.2.1

private lemma ekelandSeq_succ_pt_mem [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) (n : ℕ) :
    (ekelandSeq hf hc hε x₀ (n + 1)).pt ∈ (ekelandSeq hf hc hε x₀ n).set := by
  have hinv := ekelandSeq_inv hf hf0 hinf hc hε x₀ n
  have hstep := stepState_spec hf hf0 hinf hc hε n hinv
  rcases hinv.1 with hlam0 | hlam1
  · exact hstep.2.2.2.2.2 hlam0
  · have heq := hstep.2.2.2.1 hlam1
    have hset := (hinv.2.2.2.2.2 hlam1).1
    dsimp only [ekelandSeq]
    rw [heq, hset]
    exact Set.mem_singleton _

private lemma ekelandSeq_frozen [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) {n : ℕ} (hn : (ekelandSeq hf hc hε x₀ n).lam = 1) :
    ∀ m ≥ n, (ekelandSeq hf hc hε x₀ m).pt = (ekelandSeq hf hc hε x₀ n).pt := by
  intro m hm
  induction hm with
  | refl => rfl
  | step hnm ih =>
    rename_i k
    have hk1 : (ekelandSeq hf hc hε x₀ k).lam = 1 := by
      have hle : (ekelandSeq hf hc hε x₀ n).lam ≤ (ekelandSeq hf hc hε x₀ k).lam :=
        ekelandSeq_lam_mono hf hf0 hinf hc hε x₀ hnm
      have hinv := (ekelandSeq_inv hf hf0 hinf hc hε x₀ k).1
      omega
    have hstep := (stepState_spec hf hf0 hinf hc hε k
      (ekelandSeq_inv hf hf0 hinf hc hε x₀ k)).2.2.2.1 hk1
    simp only [ekelandSeq, hstep, ih]

private lemma ekelandSeq_diam_le [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) (n : ℕ) :
    Metric.diam (ekelandSeq hf hc hε x₀ (n + 1)).set ≤
      2 * (1 / 2 : ℝ) ^ (n + 1) / c := by
  let S := ekelandSeq hf hc hε x₀
  have hinv_succ := ekelandSeq_inv hf hf0 hinf hc hε x₀ (n + 1)
  rcases hinv_succ.1 with hlam0 | hlam1
  · have hlam_n0 : (S n).lam = 0 := by
      have hle : (ekelandSeq hf hc hε x₀ n).lam ≤ (ekelandSeq hf hc hε x₀ (n + 1)).lam :=
        ekelandSeq_lam_mono hf hf0 hinf hc hε x₀ (Nat.le_succ n)
      have hinv_n := (ekelandSeq_inv hf hf0 hinf hc hε x₀ n).1
      dsimp only [S] at hlam0 ⊢
      omega
    have hinv_n := ekelandSeq_inv hf hf0 hinf hc hε x₀ n
    have hstep := stepState_spec hf hf0 hinf hc hε n hinv_n
    have hsub : (S (n + 1)).set ⊆ (S n).set := hstep.2.1
    have hpt_lt : f (S (n + 1)).pt < sInf (f '' (S n).set) + (1 / 2 : ℝ) ^ (n + 1) :=
      hstep.2.2.2.2.1 hlam_n0
    have hset_succ : (S (n + 1)).set =
        lowerSection (perturbFn f c (S (n + 1)).pt) (f (S (n + 1)).pt - (S (n + 1)).eps) :=
      hinv_succ.2.2.2.2.1 hlam0
    obtain ⟨_, hK_n⟩ := isBishopCompact_iff.mp hinv_n.2.1
    have himg_bdd_n : BddBelow (f '' (S n).set) := (hK_n.image hf).bddBelow
    have hrad : ∀ x ∈ (S (n + 1)).set, dist x (S (n + 1)).pt ≤ (1 / 2 : ℝ) ^ (n + 1) / c := by
      intro x hx
      have hx_in_n : x ∈ (S n).set := hsub hx
      have hinf_le : sInf (f '' (S n).set) ≤ f x := csInf_le himg_bdd_n ⟨x, hx_in_n, rfl⟩
      have hx_sec : f x + c * dist x (S (n + 1)).pt ≤ f (S (n + 1)).pt - (S (n + 1)).eps := by
        rw [hset_succ] at hx
        exact mem_lowerSection_iff.mp hx
      have heps_pos : 0 < (S (n + 1)).eps := hinv_succ.2.2.1
      rw [le_div_iff₀ hc, mul_comm]
      linarith
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    calc
      dist x y ≤ dist x (S (n + 1)).pt + dist (S (n + 1)).pt y := dist_triangle _ _ _
      _ = dist x (S (n + 1)).pt + dist y (S (n + 1)).pt := by rw [dist_comm (S (n + 1)).pt y]
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) / c + (1 / 2 : ℝ) ^ (n + 1) / c :=
          add_le_add (hrad x hx) (hrad y hy)
      _ = 2 * (1 / 2 : ℝ) ^ (n + 1) / c := by ring
  · rw [(hinv_succ.2.2.2.2.2 hlam1).1, Metric.diam_singleton]
    positivity

private lemma ekelandSeq_diam_tendsto [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f)) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (x₀ : X) :
    Tendsto (fun n : ℕ ↦ Metric.diam (ekelandSeq hf hc hε x₀ n).set) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hupper : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (n + 1) / c) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using (hpow.const_mul 2).div_const c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ Metric.diam_nonneg) (ekelandSeq_diam_le hf hf0 hinf hc hε x₀)

private lemma theorem_ekeland_of_nonneg [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hf0 : ∀ x : X, 0 ≤ f x)
    (hinf : HasRealInfimum (Set.range f))
    (x₀ : X) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ v : X, f v + c * dist v x₀ ≤ f x₀ ∧
      ∀ x : X, x ≠ v → f v < f x + c * dist v x + ε := by
  let S := ekelandSeq hf hc hε x₀
  obtain ⟨v, hv_mem, hv_shift_lim, _⟩ := proposition_may04p1_exists
    (fun n ↦ (ekelandSeq_inv hf hf0 hinf hc hε x₀ n).2.1)
    (ekelandSeq_antitone hf hf0 hinf hc hε x₀)
    (ekelandSeq_diam_tendsto hf hf0 hinf hc hε x₀)
    (ekelandSeq_succ_pt_mem hf hf0 hinf hc hε x₀)
  have hv_lim : Tendsto (fun n : ℕ ↦ (S n).pt) atTop (𝓝 v) :=
    (tendsto_add_atTop_iff_nat 1).mp hv_shift_lim
  refine ⟨v, ?_, ?_⟩
  · have hinv0 := ekelandSeq_inv hf hf0 hinf hc hε x₀ 0
    have hpt0 : (S 0).pt = x₀ := (mkStateFromPoint_spec hf hf0 hinf hc hε x₀).2
    have hv0 : v ∈ (S 0).set := hv_mem 0
    rcases hinv0.1 with hlam0 | hlam1
    · rw [hinv0.2.2.2.2.1 hlam0, hpt0] at hv0
      have hv_ineq : f v + c * dist v x₀ ≤ f x₀ - (S 0).eps := mem_lowerSection_iff.mp hv0
      linarith [hinv0.2.2.1]
    · rw [(hinv0.2.2.2.2.2 hlam1).1, hpt0, Set.mem_singleton_iff] at hv0
      subst hv0
      simp
  · intro x hxv
    by_cases hfrozen : ∃ n : ℕ, (S n).lam = 1
    · obtain ⟨n, hn⟩ := hfrozen
      have hev : ∀ᶠ m in atTop, (S m).pt = (S n).pt := by
        filter_upwards [eventually_ge_atTop n] with m hm
        exact ekelandSeq_frozen hf hf0 hinf hc hε x₀ hn m hm
      have hv_eq : v = (S n).pt :=
        tendsto_nhds_unique hv_lim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      have hmin := ((ekelandSeq_inv hf hf0 hinf hc hε x₀ n).2.2.2.2.2 hn).2
      rw [hv_eq] at hxv ⊢
      exact hmin x hxv
    · push Not at hfrozen
      have hall0 : ∀ n : ℕ, (S n).lam = 0 := fun n ↦
        ((ekelandSeq_inv hf hf0 hinf hc hε x₀ n).1).resolve_right (hfrozen n)
      by_contra hnot
      push Not at hnot
      have hstrict : f x + c * dist x v + ε / 2 < f v := by
        rw [dist_comm]
        linarith
      have hlim_lhs : Tendsto (fun n : ℕ ↦ f x + c * dist x (S n).pt + ε / 2) atTop
          (𝓝 (f x + c * dist x v + ε / 2)) := by
        have hd : Tendsto (fun n : ℕ ↦ dist x (S n).pt) atTop (𝓝 (dist x v)) :=
          (continuous_const.dist continuous_id).tendsto v |>.comp hv_lim
        exact ((hd.const_mul c).const_add (f x)).add_const (ε / 2)
      have hlim_rhs : Tendsto (fun n : ℕ ↦ f (S n).pt) atTop (𝓝 (f v)) :=
        (hf.tendsto v).comp hv_lim
      have hev_ineq : ∀ᶠ n in atTop,
          f x + c * dist x (S n).pt + ε / 2 < f (S n).pt :=
        Filter.Tendsto.eventually_lt hlim_lhs hlim_rhs hstrict
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_ineq
      have hx_in_all : ∀ n ≥ N, x ∈ (S n).set := by
        intro n hn
        have hn_ineq := hN n hn
        have hinvn := ekelandSeq_inv hf hf0 hinf hc hε x₀ n
        rw [hinvn.2.2.2.2.1 (hall0 n), mem_lowerSection_iff]
        dsimp only [perturbFn]
        linarith [hinvn.2.2.2.1]
      have hdist_le : ∀ n ≥ N, dist x v ≤ Metric.diam (S n).set := by
        intro n hn
        have hKn_comp : IsCompact (S n).set :=
          (isBishopCompact_iff.mp (ekelandSeq_inv hf hf0 hinf hc hε x₀ n).2.1).2
        exact Metric.dist_le_diam_of_mem hKn_comp.isBounded (hx_in_all n hn) (hv_mem n)
      have hdist_zero : dist x v ≤ 0 := by
        refine ge_of_tendsto' (ekelandSeq_diam_tendsto hf hf0 hinf hc hε x₀) fun n ↦ ?_
        by_cases hn : N ≤ n
        · exact hdist_le n hn
        · have hKn_comp : IsCompact (S n).set :=
            (isBishopCompact_iff.mp (ekelandSeq_inv hf hf0 hinf hc hε x₀ n).2.1).2
          exact le_trans (hdist_le N le_rfl)
            (Metric.diam_mono (ekelandSeq_antitone hf hf0 hinf hc hε x₀ (Nat.le_of_not_ge hn))
              hKn_comp.isBounded)
      have hpos_dist : 0 < dist x v := dist_pos.mpr hxv
      linarith

end InductiveConstruction

section MainTheorems

variable {X : Type u} [MetricSpace X]

/-- Theorem (`\label{Ekeland}`, constructive Ekeland variational principle): let $f$ be a
continuous real-valued mapping on a locally compact metric space $X$ such that $\inf f$ exists.
Given $x_0 \in X$, $c > 0$, and $\varepsilon > 0$, there exists $v \in X$ such that
$f(v) + c\rho(v, x_0) \le f(x_0)$ and $f(v) < f(x) + c\rho(v, x) + \varepsilon$ for all
$x \neq v$ in $X$. -/
theorem theorem_ekeland [ProperSpace X]
    {f : X → ℝ} (hf : Continuous f) (hinf : HasRealInfimum (Set.range f))
    (x₀ : X) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ v : X, f v + c * dist v x₀ ≤ f x₀ ∧
      ∀ x : X, x ≠ v → f v < f x + c * dist v x + ε := by
  obtain ⟨_, hbdd⟩ := hasRealInfimum_iff.mp hinf
  let m := sInf (Set.range f)
  let f₀ : X → ℝ := fun x ↦ f x - m
  have hf₀cont : Continuous f₀ := hf.sub continuous_const
  have hf₀nonneg : ∀ x : X, 0 ≤ f₀ x := fun x ↦ sub_nonneg.mpr (csInf_le hbdd ⟨x, rfl⟩)
  have hf₀inf : HasRealInfimum (Set.range f₀) :=
    hasRealInfimum_iff.mpr ⟨⟨f₀ x₀, x₀, rfl⟩, ⟨0, by rintro _ ⟨x, rfl⟩; exact hf₀nonneg x⟩⟩
  obtain ⟨v, hv1, hv2⟩ := theorem_ekeland_of_nonneg hf₀cont hf₀nonneg hf₀inf x₀ hc hε
  refine ⟨v, ?_, fun x hxv ↦ ?_⟩
  · dsimp only [f₀] at hv1
    linarith
  · have h := hv2 x hxv
    dsimp only [f₀] at h
    linarith

/-- Corollary: let $f$ be a uniformly continuous mapping on a locally compact
metric space $X$ such that $\inf f$ exists, let $\varepsilon > 0$, and let $x_0 \in X$ satisfy
$f(x_0) < \inf_{x \in X} f + \varepsilon$. Then for every $\lambda > 0$ there exists $v \in X$
such that $f(v) \le f(x_0)$, $\rho(v, x_0) < \sqrt{\varepsilon}$, and
$f(v) < f(x) + \sqrt{\varepsilon}\rho(v, x) + \varepsilon$ whenever $x \in X$ and $x \neq v$. -/
theorem corollary_ekecor [ProperSpace X]
    {f : X → ℝ} (hf : UniformContinuous f) (hinf : HasRealInfimum (Set.range f))
    {ε : ℝ} (hε : 0 < ε) {x₀ : X} (hx₀ : f x₀ < sInf (Set.range f) + ε) :
    ∀ lam : ℝ, 0 < lam →
      ∃ v : X, f v ≤ f x₀ ∧ dist v x₀ < Real.sqrt ε ∧
        ∀ x : X, x ≠ v → f v < f x + Real.sqrt ε * dist v x + ε := by
  intro _ _
  have hsqrt : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨v, hv1, hv2⟩ := theorem_ekeland hf.continuous hinf x₀ hsqrt hε
  obtain ⟨_, hbdd⟩ := hasRealInfimum_iff.mp hinf
  have hinf_le : sInf (Set.range f) ≤ f v := csInf_le hbdd ⟨v, rfl⟩
  have hdist_nonneg : 0 ≤ Real.sqrt ε * dist v x₀ := mul_nonneg (le_of_lt hsqrt) dist_nonneg
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε)
  refine ⟨v, by linarith, ?_, hv2⟩
  nlinarith

/-- Two-parameter approximate-minimum corollary of `theorem_ekeland`: given $\varepsilon > 0$,
$\lambda > 0$, and $f(x_0) < \inf_{x \in X} f + \varepsilon$, there exists $v \in X$ with
$f(v) \le f(x_0)$, $\rho(v, x_0) < \lambda$, and
$f(v) < f(x) + (\varepsilon / \lambda)\rho(v, x) + \varepsilon$ for all $x \neq v$. -/
theorem corollary_ekecor_param [ProperSpace X]
    {f : X → ℝ} (hf : UniformContinuous f) (hinf : HasRealInfimum (Set.range f))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X} (hx₀ : f x₀ < sInf (Set.range f) + ε) :
    ∃ v : X, f v ≤ f x₀ ∧ dist v x₀ < lam ∧
      ∀ x : X, x ≠ v → f v < f x + (ε / lam) * dist v x + ε := by
  have hc : 0 < ε / lam := div_pos hε hlam
  obtain ⟨v, hv1, hv2⟩ := theorem_ekeland hf.continuous hinf x₀ hc hε
  obtain ⟨_, hbdd⟩ := hasRealInfimum_iff.mp hinf
  have hinf_le : sInf (Set.range f) ≤ f v := csInf_le hbdd ⟨v, rfl⟩
  have hdist_nonneg : 0 ≤ (ε / lam) * dist v x₀ := mul_nonneg (le_of_lt hc) dist_nonneg
  refine ⟨v, by linarith, ?_, hv2⟩
  have hlt : (ε / lam) * dist v x₀ < ε := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hlam] at hlt
  nlinarith

/-- Non-vacuity witness on $\mathbb{R}$ confirming that the hypotheses of `theorem_ekeland` are
jointly satisfied on a non-degenerate locally compact metric space. -/
theorem theorem_ekeland_real_sq_nonvacuous :
    ∃ v : ℝ, v ^ 2 + 1 * dist v 1 ≤ (1 : ℝ) ^ 2 ∧
      ∀ x : ℝ, x ≠ v → v ^ 2 < x ^ 2 + 1 * dist v x + (1 / 2 : ℝ) := by
  have hf : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
  have hinf : HasRealInfimum (Set.range (fun x : ℝ ↦ x ^ 2)) :=
    hasRealInfimum_iff.mpr ⟨⟨0, 0, by norm_num⟩, ⟨0, by rintro _ ⟨x, rfl⟩; exact sq_nonneg x⟩⟩
  exact theorem_ekeland hf hinf 1 zero_lt_one (by norm_num)

end MainTheorems

end Papers.arxiv_2606_10339
