module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Papers.arxiv_2609_18656.FiniteSum

/-!
# Periodic-Refresh Unbiased Compressed Variance Reduction for Finite-Sum Problems (DVR-Q-FS)

Formalization of Section 5.2 and Appendices C.2 & C.4 of *Revisiting Distributed Sign-Based
Variance Reduction* (Wei Jiang, Zechao Li, Lijun Zhang, `arXiv:2609.18656v1`), using only standard
Lean axioms: the two-stage recursive product-space execution of Algorithm 2 (DVR-Q-FS, Eq. (32)
`\label{eq:fs-recursion}`) with unbiased compressed downlink updates $x_{t+1} = x_t - \eta Q(z_t)$,
Lemma C.1 (`\label{lemma:fs-tracking}`, Eq. (C.4) `\label{eq:fs-q-average-error}`), Eq. (C.6),
Theorem 8 (`\label{thm:fs-master-l2}`, Eqs. (38)–(39)), Corollary 9
(`\label{cor:fs-complexity-l2}`, Eqs. (40)–(41)), the post-corollary worker-scaling remark
$n \le O(\sqrt{m})$, and genuine heterogeneous randomized non-vacuity witnesses.

## Source correspondence

* `main_finite_sum.tex`: Section 5.2 (lines 95–143), Eq. (32), Theorem 8
  (`\label{thm:fs-master-l2}`, Eqs. (38)–(39)),
  Corollary 9 (`\label{cor:fs-complexity-l2}`, Eqs. (40)–(41)), and the worker scaling remark
  $n \le O(\sqrt{m})$.
* `finite_sum_proofs.tex`: Appendix C.2 DVR-Q-FS tracking error
  bound (lines 115–139, Eq. (C.4) `\label{eq:fs-q-average-error}`) and Appendix C.4 proof of
  Theorem 8 and Corollary 9 (lines 213–289, Eq. (C.6) `\label{eq:fs-q-descent}`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_18656

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Two-Stage Recursive Product-Space Execution of DVR-Q-FS -/
section RecursiveAlgorithm
universe u

/-- Two-stage product history space after `t` transitions of DVR-Q-FS: stage one draws a fresh
downlink compression seed $\psi_t \sim \nu$, and stage two draws worker indices and uplink seeds. -/
abbrev DvrQFsHist (n m : ℕ) (Ψ : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | t + 1 => (DvrQFsHist n m Ψ t × Ψ) × FsStepSample n m Ψ
/-- Pre-uplink intermediate history space $\mathcal{F}_t = \mathcal{G}_t \times \Psi$. -/
abbrev DvrQFsPreHist (n m : ℕ) (Ψ : Type u) (t : ℕ) := DvrQFsHist n m Ψ t × Ψ
/-- Canonical product measurable-space structure on `DvrQFsHist n m Ψ t`. -/
instance instMeasurableSpaceDvrQFsHist (n m : ℕ) (Ψ : Type u) [MeasurableSpace Ψ] :
    (t : ℕ) → MeasurableSpace (DvrQFsHist n m Ψ t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u + 1})
  | t + 1 =>
    let _ := instMeasurableSpaceDvrQFsHist n m Ψ t
    inferInstanceAs (MeasurableSpace ((DvrQFsHist n m Ψ t × Ψ) × FsStepSample n m Ψ))
/-- Two-stage product probability measure on `DvrQFsHist n m Ψ t`. -/
def dvrQFsMeasure (n m : ℕ) {Ψ : Type u} [MeasurableSpace Ψ] (ν : Measure Ψ) :
    (t : ℕ) → Measure (DvrQFsHist n m Ψ t)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => ((dvrQFsMeasure n m ν t).prod ν).prod (fsStepMeasure n m ν)
/-- At step `0`, `dvrQFsMeasure` is `Measure.dirac PUnit.unit`. -/
@[simp, grind =] theorem dvrQFsMeasure_zero (n m : ℕ) {Ψ : Type u} [MeasurableSpace Ψ]
    (ν : Measure Ψ) : dvrQFsMeasure n m ν 0 = Measure.dirac PUnit.unit := by rfl
/-- At step `t + 1`, `dvrQFsMeasure` appends the downlink seed measure `ν` and `fsStepMeasure`. -/
@[simp, grind =] theorem dvrQFsMeasure_succ (n m : ℕ) {Ψ : Type u} [MeasurableSpace Ψ]
    (ν : Measure Ψ) (t : ℕ) : dvrQFsMeasure n m ν (t + 1) =
      ((dvrQFsMeasure n m ν t).prod ν).prod (fsStepMeasure n m ν) := by rfl
/-- `dvrQFsMeasure n m ν t` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureDvrQFsMeasure (n m : ℕ) [NeZero m] {Ψ : Type u}
    [MeasurableSpace Ψ] (ν : Measure Ψ) [IsProbabilityMeasure ν] :
    ∀ t : ℕ, IsProbabilityMeasure (dvrQFsMeasure n m ν t)
  | 0 => by rw [dvrQFsMeasure_zero]; exact Measure.dirac.isProbabilityMeasure
  | t + 1 => by
    have := instIsProbabilityMeasureDvrQFsMeasure n m ν t
    rw [dvrQFsMeasure_succ]; exact Measure.prod.instIsProbabilityMeasure _ _
/-- Canonical prefix projection from horizon-`K` history to step-`t` history for `t ≤ K`. -/
def dvrQFsProj {n m : ℕ} {Ψ : Type u} :
    ∀ {t K : ℕ}, t ≤ K → DvrQFsHist n m Ψ K → DvrQFsHist n m Ψ t
  | 0, 0, _, hist => hist
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | t, K + 1, h, hist => if heq : t = K + 1 then heq ▸ hist
    else dvrQFsProj (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) hist.1.1
/-- Prefix projection at equal horizons is the identity. -/
@[simp, grind =] theorem dvrQFsProj_self {n m : ℕ} {Ψ : Type u} {t : ℕ}
    (hist : DvrQFsHist n m Ψ t) : dvrQFsProj (le_refl t) hist = hist := by
  cases t with | zero => rfl | succ k => simp [dvrQFsProj]
/-- Prefix projection from `K + 1` to `t ≤ K` drops the last downlink seed and uplink sample. -/
@[simp, grind =] theorem dvrQFsProj_step {n m : ℕ} {Ψ : Type u} {t K : ℕ} (h : t ≤ K)
    (hist : DvrQFsHist n m Ψ K) (ψ : Ψ) (s : FsStepSample n m Ψ) :
    dvrQFsProj (Nat.le_succ_of_le h) ((hist, ψ), s) = dvrQFsProj h hist := by
  have hne : t ≠ K + 1 := by omega
  simp [dvrQFsProj, hne]
/-- Every prefix projection `dvrQFsProj` is measure-preserving between product history measures. -/
theorem measurePreserving_dvrQFsProj {n m : ℕ} [NeZero m] {Ψ : Type u} [MeasurableSpace Ψ]
    (ν : Measure Ψ) [IsProbabilityMeasure ν] {t K : ℕ} (h : t ≤ K) :
    MeasurePreserving (dvrQFsProj (n := n) (m := m) (Ψ := Ψ) h)
      (dvrQFsMeasure n m ν K) (dvrQFsMeasure n m ν t) := by
  induction K with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero h; exact MeasurePreserving.id _
  | succ k ih =>
    by_cases hlt : t ≤ k
    · have hfun : dvrQFsProj (n := n) (m := m) (Ψ := Ψ) h =
          dvrQFsProj hlt ∘ Prod.fst ∘ Prod.fst := by
        funext ⟨⟨hist, ψ⟩, s⟩; exact dvrQFsProj_step hlt hist ψ s
      rw [hfun, dvrQFsMeasure_succ]
      exact (ih hlt).comp
        (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_fst)
    · obtain rfl : t = k + 1 := by omega
      have hfun : dvrQFsProj (n := n) (m := m) (Ψ := Ψ) h = id := funext dvrQFsProj_self
      rw [hfun]; exact MeasurePreserving.id _

section StateDefs
variable {n m d : ℕ} {Ψ : Type u} (P : FiniteSumProblem n m d)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ)
/-- Joint iterate and gradient-tracker state $(x_t, z_t)$ of Algorithm 2 (DVR-Q-FS). -/
def dvrQFsState :
    (t : ℕ) → DvrQFsHist n m Ψ t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (x₁, fsGlobalGrad P.gradComp x₁)
  | t + 1, ((hist, ψ), s) =>
    let st := dvrQFsState t hist
    let xNext := st.1 - η • Q ψ st.2
    let zNext := if (t + 1) % q = 0 then fsGlobalGrad P.gradComp xNext
      else st.2 + (n : ℝ)⁻¹ • ∑ j : Fin n, Q (s j).2 (fsPairDiff P j (s j).1 xNext st.1)
    (xNext, zNext)
/-- Iterate $x_t$ of DVR-Q-FS at step `t`. -/
def dvrQFsX (t : ℕ) (hist : DvrQFsHist n m Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrQFsState P Q x₁ η q t hist).1
/-- Server gradient tracker $z_t$ of DVR-Q-FS at step `t`. -/
def dvrQFsZ (t : ℕ) (hist : DvrQFsHist n m Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrQFsState P Q x₁ η q t hist).2
/-- Tracking error $e_t = z_t - \nabla f(x_t)$ of DVR-Q-FS at step `t`. -/
def dvrQFsErr (t : ℕ) (hist : DvrQFsHist n m Ψ t) : EuclideanSpace ℝ (Fin d) :=
  dvrQFsZ P Q x₁ η q t hist - fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist)
/-- Horizon-`K` lifted iterate $x_t$ on `DvrQFsHist n m Ψ K`. -/
def dvrQFsXAt (K : ℕ) (t : Fin K) (hist : DvrQFsHist n m Ψ K) : EuclideanSpace ℝ (Fin d) :=
  dvrQFsX P Q x₁ η q t.1 (dvrQFsProj (Nat.le_of_lt t.2) hist)
/-- Defining formula for `dvrQFsX`. -/
theorem dvrQFsX_def (t : ℕ) :
    dvrQFsX P Q x₁ η q t = fun hist ↦ (dvrQFsState P Q x₁ η q t hist).1 := by rfl
/-- Defining formula for `dvrQFsZ`. -/
theorem dvrQFsZ_def (t : ℕ) :
    dvrQFsZ P Q x₁ η q t = fun hist ↦ (dvrQFsState P Q x₁ η q t hist).2 := by rfl
/-- Defining formula for `dvrQFsErr`. -/
theorem dvrQFsErr_def (t : ℕ) : dvrQFsErr P Q x₁ η q t = fun hist ↦
    dvrQFsZ P Q x₁ η q t hist - fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist) := by rfl
/-- Pointwise evaluation of `dvrQFsErr`. -/
@[simp, grind =] theorem dvrQFsErr_apply (t : ℕ) (hist : DvrQFsHist n m Ψ t) :
    dvrQFsErr P Q x₁ η q t hist =
      dvrQFsZ P Q x₁ η q t hist - fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist) := by rfl
/-- Defining formula for `dvrQFsXAt`. -/
theorem dvrQFsXAt_def (K : ℕ) (t : Fin K) : dvrQFsXAt P Q x₁ η q K t = fun hist ↦
    dvrQFsX P Q x₁ η q t.1 (dvrQFsProj (Nat.le_of_lt t.2) hist) := by rfl
/-- Pointwise evaluation of `dvrQFsXAt`. -/
@[simp, grind =] theorem dvrQFsXAt_apply (K : ℕ) (t : Fin K) (hist : DvrQFsHist n m Ψ K) :
    dvrQFsXAt P Q x₁ η q K t hist =
      dvrQFsX P Q x₁ η q t.1 (dvrQFsProj (Nat.le_of_lt t.2) hist) := by rfl
/-- Initial iterate `dvrQFsX` at step `0` equals `x₁`. -/
@[simp, grind =] theorem dvrQFsX_zero (hist : DvrQFsHist n m Ψ 0) :
    dvrQFsX P Q x₁ η q 0 hist = x₁ := by rfl
/-- Initial tracker `dvrQFsZ` at step `0` equals the exact gradient at `x₁`. -/
@[simp, grind =] theorem dvrQFsZ_zero (hist : DvrQFsHist n m Ψ 0) :
    dvrQFsZ P Q x₁ η q 0 hist = fsGlobalGrad P.gradComp x₁ := by rfl
/-- Unbiased compressed downlink update $x_{t+1} = x_t - \eta Q(\psi_t, z_t)$ of DVR-Q-FS. -/
@[simp, grind =] theorem dvrQFsX_succ (t : ℕ) (hist : DvrQFsHist n m Ψ t) (ψ : Ψ)
    (s : FsStepSample n m Ψ) : dvrQFsX P Q x₁ η q (t + 1) ((hist, ψ), s) =
      dvrQFsX P Q x₁ η q t hist - η • Q ψ (dvrQFsZ P Q x₁ η q t hist) := by rfl
/-- Tracker value at a refresh step `(t + 1) % q = 0`. -/
theorem dvrQFsZ_succ_of_mod_eq_zero {t : ℕ} (ht : (t + 1) % q = 0)
    (hist : DvrQFsHist n m Ψ t) (ψ : Ψ) (s : FsStepSample n m Ψ) :
    dvrQFsZ P Q x₁ η q (t + 1) ((hist, ψ), s) =
      fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q (t + 1) ((hist, ψ), s)) := by
  simp [dvrQFsZ, dvrQFsX, dvrQFsState, ht]
/-- Tracker update at an ordinary step `(t + 1) % q ≠ 0`. -/
theorem dvrQFsZ_succ_of_mod_ne_zero {t : ℕ} (ht : (t + 1) % q ≠ 0)
    (hist : DvrQFsHist n m Ψ t) (ψ : Ψ) (s : FsStepSample n m Ψ) :
    dvrQFsZ P Q x₁ η q (t + 1) ((hist, ψ), s) = dvrQFsZ P Q x₁ η q t hist +
      (n : ℝ)⁻¹ • ∑ j : Fin n, Q (s j).2 (fsPairDiff P j (s j).1
        (dvrQFsX P Q x₁ η q (t + 1) ((hist, ψ), s)) (dvrQFsX P Q x₁ η q t hist)) := by
  simp [dvrQFsZ, dvrQFsX, dvrQFsState, ht]
/-- At any refresh step `t % q = 0`, the tracking error vanishes pointwise. -/
theorem dvrQFsErr_eq_zero_of_mod_eq_zero {t : ℕ} (ht : t % q = 0)
    (hist : DvrQFsHist n m Ψ t) : dvrQFsErr P Q x₁ η q t hist = 0 := by
  cases t with
  | zero => simp [dvrQFsErr_apply]
  | succ k =>
    rcases hist with ⟨⟨h0, ψ⟩, s⟩
    rw [dvrQFsErr_apply, dvrQFsZ_succ_of_mod_eq_zero P Q x₁ η q ht h0 ψ s, sub_self]
end StateDefs

section MomentDefs
variable {n m d : ℕ} {Ψ : Type u} [MeasurableSpace Ψ]
  (P : FiniteSumProblem n m d)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) (ν : Measure Ψ)
/-- Mean-squared tracking error $E_t = \mathbb{E}\|z_t - \nabla f(x_t)\|_2^2$ for DVR-Q-FS. -/
def dvrQFsE (t : ℕ) : ℝ :=
  ∫ hist, ‖dvrQFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrQFsMeasure n m ν t)
/-- Defining formula for `dvrQFsE`. -/
theorem dvrQFsE_def (t : ℕ) : dvrQFsE P Q x₁ η q ν t =
    ∫ hist, ‖dvrQFsErr P Q x₁ η q t hist‖ ^ 2 ∂(dvrQFsMeasure n m ν t) := by rfl
/-- `dvrQFsE` is nonnegative. -/
theorem dvrQFsE_nonneg (t : ℕ) : 0 ≤ dvrQFsE P Q x₁ η q ν t :=
  integral_nonneg fun _ ↦ sq_nonneg _
/-- Expected squared tracker norm $Z_t = \mathbb{E}\|z_t\|_2^2$ for DVR-Q-FS. -/
def dvrQFsZSq (t : ℕ) : ℝ :=
  ∫ hist, ‖dvrQFsZ P Q x₁ η q t hist‖ ^ 2 ∂(dvrQFsMeasure n m ν t)
/-- Defining formula for `dvrQFsZSq`. -/
theorem dvrQFsZSq_def (t : ℕ) : dvrQFsZSq P Q x₁ η q ν t =
    ∫ hist, ‖dvrQFsZ P Q x₁ η q t hist‖ ^ 2 ∂(dvrQFsMeasure n m ν t) := by rfl
/-- `dvrQFsZSq` is nonnegative. -/
theorem dvrQFsZSq_nonneg (t : ℕ) : 0 ≤ dvrQFsZSq P Q x₁ η q ν t :=
  integral_nonneg fun _ ↦ sq_nonneg _
end MomentDefs

section MemLpRecursion
variable {n m d : ℕ} [NeZero n] [NeZero m] {Ψ : Type u} [MeasurableSpace Ψ]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}

private lemma memLp_dvrQFsX_and_Z (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q t : ℕ) :
    MemLp (dvrQFsX P Q x₁ η q t) 2 (dvrQFsMeasure n m ν t) ∧
      MemLp (dvrQFsZ P Q x₁ η q t) 2 (dvrQFsMeasure n m ν t) := by
  induction t with
  | zero => rw [dvrQFsMeasure_zero]; exact ⟨memLp_const x₁, memLp_const _⟩
  | succ k ih =>
    rcases ih with ⟨hx, hz⟩
    let xNextPre : DvrQFsPreHist n m Ψ k → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ dvrQFsX P Q x₁ η q k p.1 - η • Q p.2 (dvrQFsZ P Q x₁ η q k p.1)
    have hxNextPre : MemLp xNextPre 2 ((dvrQFsMeasure n m ν k).prod ν) :=
      memLp_prod_downlink_step hQ hQ_meas hx hz η
    have hx_succ : MemLp (dvrQFsX P Q x₁ η q (k + 1)) 2 (dvrQFsMeasure n m ν (k + 1)) := by
      rw [dvrQFsMeasure_succ]; exact hxNextPre.comp_fst (fsStepMeasure n m ν)
    refine ⟨hx_succ, ?_⟩
    by_cases hmod : (k + 1) % q = 0
    · have hz_eq : dvrQFsZ P Q x₁ η q (k + 1) =
          fun p ↦ fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q (k + 1) p) :=
        funext fun ⟨⟨hist, ψ⟩, s⟩ ↦ dvrQFsZ_succ_of_mod_eq_zero P Q x₁ η q hmod hist ψ s
      rw [hz_eq, dvrQFsMeasure_succ]; rw [dvrQFsMeasure_succ] at hx_succ
      exact memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global hx_succ
    · have hz_eq : dvrQFsZ P Q x₁ η q (k + 1) =
          fun p : DvrQFsPreHist n m Ψ k × FsStepSample n m Ψ ↦
            dvrQFsZ P Q x₁ η q k p.1.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2
              (fsPairDiff P j (p.2 j).1 (xNextPre p.1) (dvrQFsX P Q x₁ η q k p.1.1)) :=
        funext fun ⟨⟨hist, ψ⟩, s⟩ ↦ dvrQFsZ_succ_of_mod_ne_zero P Q x₁ η q hmod hist ψ s
      rw [hz_eq, dvrQFsMeasure_succ]
      exact memLp_prod_fs_tracker_step P hQ hQ_meas (hx.comp_fst ν) hxNextPre (hz.comp_fst ν)

/-- The iterate `dvrQFsX` lies in $L^2$ under `dvrQFsMeasure` at every step `t`. -/
theorem memLp_dvrQFsX (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q t : ℕ) : MemLp (dvrQFsX P Q x₁ η q t) 2 (dvrQFsMeasure n m ν t) :=
  (memLp_dvrQFsX_and_Z P hQ hQ_meas x₁ η q t).1
/-- The tracker `dvrQFsZ` lies in $L^2$ under `dvrQFsMeasure` at every step `t`. -/
theorem memLp_dvrQFsZ (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q t : ℕ) : MemLp (dvrQFsZ P Q x₁ η q t) 2 (dvrQFsMeasure n m ν t) :=
  (memLp_dvrQFsX_and_Z P hQ hQ_meas x₁ η q t).2
/-- The tracking error `dvrQFsErr` lies in $L^2$ under `dvrQFsMeasure` at every step `t`. -/
theorem memLp_dvrQFsErr (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q t : ℕ) : MemLp (dvrQFsErr P Q x₁ η q t) 2 (dvrQFsMeasure n m ν t) := by
  rw [dvrQFsErr_def]
  exact (memLp_dvrQFsZ P hQ hQ_meas x₁ η q t).sub (memLp_grad_of_hasLipschitzGrad
    P.hasLipschitzGrad_global (memLp_dvrQFsX P hQ hQ_meas x₁ η q t))
/-- Every horizon-`K` lifted iterate `dvrQFsXAt` lies in $L^2$ under `dvrQFsMeasure`. -/
theorem memLp_dvrQFsXAt (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    (η : ℝ) (q K : ℕ) (t : Fin K) :
    MemLp (dvrQFsXAt P Q x₁ η q K t) 2 (dvrQFsMeasure n m ν K) :=
  (memLp_dvrQFsX P hQ hQ_meas x₁ η q t.1).comp_measurePreserving
    (measurePreserving_dvrQFsProj ν (Nat.le_of_lt t.2))
end MemLpRecursion
end RecursiveAlgorithm

/-! ### Tracking Error Analysis for DVR-Q-FS (`\label{lemma:fs-tracking}`, Eq. (C.4)) -/
section TrackingError
universe u
variable {n m d : ℕ} {Ψ : Type u} [MeasurableSpace Ψ] {ν : Measure Ψ}
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}

/-- At any refresh step `t % q = 0`, the expected squared tracking error of DVR-Q-FS vanishes. -/
theorem dvrQFsE_eq_zero_of_mod_eq_zero (P : FiniteSumProblem n m d)
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) {t : ℕ} (ht : t % q = 0) :
    dvrQFsE P Q x₁ η q ν t = 0 := by
  rw [dvrQFsE_def]
  have hzero : (fun hist ↦ ‖dvrQFsErr P Q x₁ η q t hist‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext hist; rw [dvrQFsErr_eq_zero_of_mod_eq_zero P Q x₁ η q ht hist, norm_zero, sq, mul_zero]
  rw [hzero, integral_zero]

variable [NeZero n] [NeZero m] [NeZero d] [IsProbabilityMeasure ν]

/-- One-step expected squared tracking-error recursion at any ordinary step `(t + 1) % q ≠ 0`
for DVR-Q-FS: $E_{t+1} \le E_t + \frac{(1 + \omega)^2 L^2 \eta^2}{n} Z_t$. -/
theorem dvrQFsE_succ_le (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) {t : ℕ} (ht : (t + 1) % q ≠ 0) :
    dvrQFsE P Q x₁ η q ν (t + 1) ≤
      dvrQFsE P Q x₁ η q ν t +
        ((1 + ω) ^ 2 * P.L ^ 2 * η ^ 2 / (n : ℝ)) * dvrQFsZSq P Q x₁ η q ν t := by
  have hω : 0 ≤ ω := hQ.nonneg
  have hx := memLp_dvrQFsX (ν := ν) P hQ hQ_meas x₁ η q t
  have hz := memLp_dvrQFsZ (ν := ν) P hQ hQ_meas x₁ η q t
  have herr := memLp_dvrQFsErr (ν := ν) P hQ hQ_meas x₁ η q t
  let xNextPre : DvrQFsPreHist n m Ψ t → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ dvrQFsX P Q x₁ η q t p.1 - η • Q p.2 (dvrQFsZ P Q x₁ η q t p.1)
  have hxNextPre : MemLp xNextPre 2 ((dvrQFsMeasure n m ν t).prod ν) :=
    memLp_prod_downlink_step hQ hQ_meas hx hz η
  have htrack := integral_prod_fs_tracking_step_le P hQ hQ_meas
    (hx.comp_fst ν) hxNextPre (hz.comp_fst ν)
  have hmove := integral_prod_downlink_movement_le hQ hQ_meas (xCurr := dvrQFsX P Q x₁ η q t) hz η
  have hlhs : (fun p : DvrQFsPreHist n m Ψ t × FsStepSample n m Ψ ↦
        ‖dvrQFsErr P Q x₁ η q (t + 1) p‖ ^ 2) =
      fun p ↦ ‖(dvrQFsZ P Q x₁ η q t p.1.1 + (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2
          (fsPairDiff P j (p.2 j).1 (xNextPre p.1) (dvrQFsX P Q x₁ η q t p.1.1))) -
        fsGlobalGrad P.gradComp (xNextPre p.1)‖ ^ 2 := by
    funext ⟨⟨hist, ψ⟩, s⟩
    rw [dvrQFsErr_apply, dvrQFsZ_succ_of_mod_ne_zero P Q x₁ η q ht hist ψ s]; rfl
  have hprev : ∫ p : DvrQFsPreHist n m Ψ t,
      ‖dvrQFsZ P Q x₁ η q t p.1 - fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t p.1)‖ ^ 2
        ∂((dvrQFsMeasure n m ν t).prod ν) = dvrQFsE P Q x₁ η q ν t :=
    integral_comp_measurePreserving MeasureTheory.measurePreserving_fst
      (herr.aestronglyMeasurable.norm.pow 2)
  rw [dvrQFsE_def, dvrQFsMeasure_succ, hlhs]
  rw [hprev] at htrack
  have hmul := mul_le_mul_of_nonneg_left hmove
    (show 0 ≤ (1 + ω) * P.L ^ 2 / (n : ℝ) by positivity)
  rw [← dvrQFsZSq_def] at hmul
  linarith [show ((1 + ω) * P.L ^ 2 / (n : ℝ)) * ((1 + ω) * η ^ 2 * dvrQFsZSq P Q x₁ η q ν t) =
    ((1 + ω) ^ 2 * P.L ^ 2 * η ^ 2 / (n : ℝ)) * dvrQFsZSq P Q x₁ η q ν t by ring]

/-- Inter-refresh local tracking-error bound (Lemma C.1, DVR-Q-FS) on `[k * q, k * q + q)`. -/
theorem lemma_fs_tracking_q_local (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) {q k t : ℕ} (hlo : k * q ≤ t) (hhi : t < k * q + q) :
    dvrQFsE P Q x₁ η q ν t ≤
      ((1 + ω) ^ 2 * P.L ^ 2 * η ^ 2 / (n : ℝ)) *
        ∑ s ∈ Finset.Ico (k * q) t, dvrQFsZSq P Q x₁ η q ν s := by
  have hloc := dvrFs_local_error_le
    (E := dvrQFsE P Q x₁ η q ν) (M := dvrQFsZSq P Q x₁ η q ν)
    (a := (1 + ω) ^ 2 * η ^ 2) (L := P.L)
    (fun _ hs ↦ dvrQFsE_eq_zero_of_mod_eq_zero P x₁ η q hs)
    (fun s hs ↦ (dvrQFsE_succ_le P hQ hQ_meas x₁ η q hs).trans_eq (by ring)) hlo hhi
  exact hloc.trans_eq (by ring)

/-- Average tracking-error bound for DVR-Q-FS (Eq. (C.4)):
$\frac{1}{K}\sum_{t=0}^{K-1} E_t \le
\frac{(1 + \omega)^2 L^2 \eta^2 (q - 1)}{n} \cdot \frac{1}{K}\sum_{t=0}^{K-1} Z_t$. -/
theorem lemma_fs_tracking_q_average (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q K : ℕ) [NeZero q] :
    (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQFsE P Q x₁ η q ν t ≤
      ((1 + ω) ^ 2 * P.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (n : ℝ)) *
        ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQFsZSq P Q x₁ η q ν t) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_pos : 0 < q := by omega
  let E := dvrQFsE P Q x₁ η q ν
  let Z := dvrQFsZSq P Q x₁ η q ν
  let C : ℝ := (1 + ω) ^ 2 * P.L ^ 2 * η ^ 2 / (n : ℝ)
  have hC : 0 ≤ C := by positivity
  have hloc : ∀ t : ℕ, E t ≤ C * ∑ s ∈ Finset.Ico ((t / q) * q) t, Z s := fun t ↦ by
    have hdiv := dvrFs_local_error_div_le hq (E := E) (M := Z)
      (a := (1 + ω) ^ 2 * η ^ 2) (L := P.L)
      (fun _ hs ↦ dvrQFsE_eq_zero_of_mod_eq_zero P x₁ η q hs)
      (fun s hs ↦ (dvrQFsE_succ_le P hQ hQ_meas x₁ η q hs).trans_eq (by ring)) t
    exact hdiv.trans_eq (by dsimp only [C]; ring)
  have hsum_loc : ∑ t ∈ Finset.range K, E t ≤
      C * ∑ t ∈ Finset.range K, ∑ s ∈ Finset.Ico ((t / q) * q) t, Z s := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hloc t
  have hswap : ∑ t ∈ Finset.range K, ∑ s ∈ Finset.Ico ((t / q) * q) t, Z s ≤
      ((q : ℝ) - 1) * ∑ s ∈ Finset.range K, Z s := by
    have hrewrite : ∀ t ∈ Finset.range K,
        ∑ s ∈ Finset.Ico ((t / q) * q) t, Z s =
          ∑ s ∈ Finset.range K, if (t / q) * q ≤ s ∧ s < t then Z s else 0 := fun t ht ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      have htK : t < K := Finset.mem_range.1 ht
      exact ⟨fun h ↦ ⟨lt_trans h.2 htK, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Finset.range K).filter (fun t ↦ (t / q) * q ≤ s ∧ s < t) ⊆
        Finset.Ico (s + 1) ((s / q) * q + q) := by
      intro t ht
      rcases (Finset.mem_filter.1 ht).2 with ⟨hlo, hlt⟩
      have hdiv_le : t / q ≤ s / q := (Nat.le_div_iff_mul_le hq_pos).2 hlo
      have ht_ub : t < (t / q) * q + q := by
        have h1 : t = (t / q) * q + t % q := by rw [mul_comm, Nat.div_add_mod]
        have h2 : t % q < q := Nat.mod_lt t hq_pos; omega
      have hmul_le : (t / q) * q ≤ (s / q) * q := Nat.mul_le_mul_right q hdiv_le
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hcard_le : ((Finset.range K).filter (fun t ↦ (t / q) * q ≤ s ∧ s < t)).card ≤ q - 1 := by
      have h1 := Finset.card_le_card hsub; rw [Nat.card_Ico] at h1
      have h2 : (s / q) * q ≤ s := Nat.div_mul_le_self s q; omega
    have hcard_cast :
        ((((Finset.range K).filter (fun t ↦ (t / q) * q ≤ s ∧ s < t)).card : ℕ) : ℝ) ≤
          (q : ℝ) - 1 := by
      have h1 : ((((Finset.range K).filter (fun t ↦ (t / q) * q ≤ s ∧ s < t)).card : ℕ) : ℝ) ≤
          ((q - 1 : ℕ) : ℝ) := Nat.cast_le.2 hcard_le
      rwa [Nat.cast_sub hq, Nat.cast_one] at h1
    exact mul_le_mul_of_nonneg_right hcard_cast (dvrQFsZSq_nonneg P Q x₁ η q ν s)
  have hcomb : ∑ t ∈ Finset.range K, E t ≤
      (C * ((q : ℝ) - 1)) * ∑ s ∈ Finset.range K, Z s :=
    (hsum_loc.trans (mul_le_mul_of_nonneg_left hswap hC)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 (Nat.cast_nonneg K))).trans_eq
    (by dsimp only [C]; ring)
end TrackingError

/-! ### Master $\ell_2$ Stationarity Theorem -/
/-- Effective geometry factor $J_Q = a (1 + \sqrt{(q - 1) / n})$
(Theorem 8, Eq. (38)). -/
def dvrQFsJQ (n q : ℕ) (a : ℝ) : ℝ := a * (1 + Real.sqrt (((q : ℝ) - 1) / (n : ℝ)))
/-- Defining formula for `dvrQFsJQ`. -/
theorem dvrQFsJQ_def (n q : ℕ) (a : ℝ) :
    dvrQFsJQ n q a = a * (1 + Real.sqrt (((q : ℝ) - 1) / (n : ℝ))) := by rfl
/-- Lower bound $a \le J_Q$ for $0 \le a$. -/
theorem a_le_dvrQFsJQ (n q : ℕ) {a : ℝ} (ha : 0 ≤ a) : a ≤ dvrQFsJQ n q a := by
  rw [dvrQFsJQ_def]
  have h1 : 1 ≤ 1 + Real.sqrt (((q : ℝ) - 1) / (n : ℝ)) := by
    linarith [Real.sqrt_nonneg (((q : ℝ) - 1) / (n : ℝ))]
  nlinarith
/-- Nonnegativity of `dvrQFsJQ` for $0 \le a$. -/
theorem dvrQFsJQ_nonneg (n q : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ dvrQFsJQ n q a :=
  ha.trans (a_le_dvrQFsJQ n q ha)
/-- Strict positivity $0 < J_Q$ for $0 < a$. -/
theorem dvrQFsJQ_pos (n q : ℕ) {a : ℝ} (ha : 0 < a) : 0 < dvrQFsJQ n q a :=
  ha.trans_le (a_le_dvrQFsJQ n q ha.le)
/-- Stepsize $\eta = \frac{1}{2 L J_Q}$ for DVR-Q-FS
(Theorem 8, Eq. (38)). -/
def dvrQFsEta (L : ℝ) (n q : ℕ) (a : ℝ) : ℝ := 1 / (2 * L * dvrQFsJQ n q a)
/-- Defining formula for `dvrQFsEta`. -/
theorem dvrQFsEta_def (L : ℝ) (n q : ℕ) (a : ℝ) :
    dvrQFsEta L n q a = 1 / (2 * L * dvrQFsJQ n q a) := by rfl
/-- Strict positivity of `dvrQFsEta` for $0 < L$ and $0 < a$. -/
theorem dvrQFsEta_pos {L : ℝ} (hL : 0 < L) (n q : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < dvrQFsEta L n q a := by
  rw [dvrQFsEta_def]; have hJ := dvrQFsJQ_pos n q ha; positivity

section MasterTheorem
universe u
variable {n m d : ℕ} [NeZero n] [NeZero m] {Ψ : Type u} [MeasurableSpace Ψ]
  {ν : Measure Ψ} [IsProbabilityMeasure ν]
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}

/-- One-step expected smooth descent for DVR-Q-FS:
$\mathbb{E} f(x_{t+1}) \le \mathbb{E} f(x_t) - \frac{\eta}{2}\mathbb{E}\|\nabla f(x_t)\|_2^2 -
\frac{\eta}{2}(1 - L (1 + \omega) \eta) Z_t + \frac{\eta}{2} E_t$. -/
theorem dvrQFs_descent_step_le (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q t : ℕ) :
    ∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q (t + 1) hist) ∂(dvrQFsMeasure n m ν (t + 1)) ≤
      (∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q t hist) ∂(dvrQFsMeasure n m ν t)) -
        (η / 2) * (∫ hist, ‖fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist)‖ ^ 2
          ∂(dvrQFsMeasure n m ν t)) -
        (η / 2) * (1 - P.L * (1 + ω) * η) * dvrQFsZSq P Q x₁ η q ν t +
        (η / 2) * dvrQFsE P Q x₁ η q ν t := by
  have hx := memLp_dvrQFsX (ν := ν) P hQ hQ_meas x₁ η q t
  have hz := memLp_dvrQFsZ (ν := ν) P hQ hQ_meas x₁ η q t
  have hxNextPre : MemLp (fun p : DvrQFsPreHist n m Ψ t ↦
      dvrQFsX P Q x₁ η q t p.1 - η • Q p.2 (dvrQFsZ P Q x₁ η q t p.1))
      2 ((dvrQFsMeasure n m ν t).prod ν) := memLp_prod_downlink_step hQ hQ_meas hx hz η
  have hnext :
      ∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q (t + 1) hist)
          ∂(dvrQFsMeasure n m ν (t + 1)) =
        ∫ p : DvrQFsPreHist n m Ψ t,
          fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q t p.1 - η • Q p.2 (dvrQFsZ P Q x₁ η q t p.1))
            ∂((dvrQFsMeasure n m ν t).prod ν) :=
    integral_comp_measurePreserving (μ₁ := dvrQFsMeasure n m ν (t + 1))
      MeasureTheory.measurePreserving_fst
      (integrable_of_hasLipschitzGrad P.hasLipschitzGrad_global hxNextPre).aestronglyMeasurable
  rw [hnext, dvrQFsZSq_def, dvrQFsE_def]
  exact integral_prod_downlink_descent_le P.hasLipschitzGrad_global hQ hQ_meas hx hz

private lemma uniformOutput_dvrQFs_gradSq_eq_avg {K : ℕ} [NeZero K]
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K t hist)‖ ^ 2) =
      (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
        ∫ hist, ‖fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist)‖ ^ 2
          ∂(dvrQFsMeasure n m ν t) := by
  rw [uniformOutputExpectation_eq_avg fun t ↦
    (memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global
      (memLp_dvrQFsXAt P hQ hQ_meas x₁ η q K t)).integrable_norm_pow' (p := 2)]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦
    integral_comp_measurePreserving (measurePreserving_dvrQFsProj ν (Nat.le_of_lt t.2))
      ((memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global
        (memLp_dvrQFsX (ν := ν) P hQ hQ_meas x₁ η q t.1)).aestronglyMeasurable.norm.pow 2)

private lemma uniformOutput_dvrQFs_gradNorm_le_sqrt_gradSq {K : ℕ} [NeZero K]
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (q : ℕ) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K t hist)‖) ≤
      Real.sqrt (uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K t hist)‖ ^ 2)) := by
  let F : Fin K × DvrQFsHist n m Ψ K → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K p.1 p.2)
  have hF : MemLp F 2 ((uniformFinMeasure K).prod (dvrQFsMeasure n m ν K)) := by
    rw [show F = fun p ↦ ∑ t : Fin K,
        (({t} : Set (Fin K)) ×ˢ (Set.univ : Set (DvrQFsHist n m Ψ K))).indicator
          (fun r : Fin K × DvrQFsHist n m Ψ K ↦
            fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K t r.2)) p by
      ext ⟨k, hist⟩
      rw [Finset.sum_eq_single k (fun t _ htk ↦ Set.indicator_of_notMem (by simp [htk.symm]) _)
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [F]]
    exact memLp_finsetSum Finset.univ fun t _ ↦
      ((memLp_grad_of_hasLipschitzGrad P.hasLipschitzGrad_global
        (memLp_dvrQFsXAt P hQ hQ_meas x₁ η q K t)).comp_measurePreserving
        MeasureTheory.measurePreserving_snd).indicator
        ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet
  rw [uniformOutputExpectation_def, uniformOutputExpectation_def]
  exact integral_norm_le_sqrt_integral_norm_sq hF

variable [NeZero d]

/-- Telescoped descent inequality for DVR-Q-FS (Eq. (C.6)): for any
stepsize $\eta > 0$,
$$\mathbb{E}\|\nabla f(x_\tau)\|_2^2 +
\left(1 - L a \eta - \frac{a^2 L^2 \eta^2 (q - 1)}{n}\right)
\frac{1}{K}\sum_{t=0}^{K-1}\mathbb{E}\|z_t\|_2^2 \le \frac{2 \Delta_0}{\eta K}.$$ -/
theorem dvrQFs_descent_le (P : FiniteSumProblem n m d)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {η Δ₀ : ℝ} (hη : 0 < η)
    (q K : ℕ) [NeZero q] [NeZero K] (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K t hist)‖ ^ 2) +
      (1 - P.L * (1 + ω) * η -
        (1 + ω) ^ 2 * P.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (n : ℝ)) *
        ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQFsZSq P Q x₁ η q ν t) ≤
      2 * Δ₀ / (η * (K : ℝ)) := by
  have htele : ∀ r : ℕ,
      (η / 2) * (∑ t ∈ Finset.range r,
          ∫ hist, ‖fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist)‖ ^ 2
            ∂(dvrQFsMeasure n m ν t)) +
        (η / 2) * (1 - P.L * (1 + ω) * η) *
          (∑ t ∈ Finset.range r, dvrQFsZSq P Q x₁ η q ν t) ≤
        (∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q 0 hist) ∂(dvrQFsMeasure n m ν 0)) -
          (∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q r hist) ∂(dvrQFsMeasure n m ν r)) +
          (η / 2) * ∑ t ∈ Finset.range r, dvrQFsE P Q x₁ η q ν t := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      have hstep := dvrQFs_descent_step_le (ν := ν) P hQ hQ_meas x₁ η q r
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hinit : ∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q 0 hist) ∂(dvrQFsMeasure n m ν 0) =
      fsGlobalObj P.fComp x₁ := by rw [dvrQFsMeasure_zero, integral_dirac]; rfl
  have hlow : P.fStar ≤
      ∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q K hist) ∂(dvrQFsMeasure n m ν K) := by
    simpa using integral_mono (integrable_const P.fStar)
      (integrable_of_hasLipschitzGrad P.hasLipschitzGrad_global
        (memLp_dvrQFsX (ν := ν) P hQ hQ_meas x₁ η q K))
      (fun hist ↦ P.lower_bound (dvrQFsX P Q x₁ η q K hist))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  let S := ∑ t ∈ Finset.range K,
    ∫ hist, ‖fsGlobalGrad P.gradComp (dvrQFsX P Q x₁ η q t hist)‖ ^ 2 ∂(dvrQFsMeasure n m ν t)
  let Z := ∑ t ∈ Finset.range K, dvrQFsZSq P Q x₁ η q ν t
  have hgap : fsGlobalObj P.fComp x₁ -
      (∫ hist, fsGlobalObj P.fComp (dvrQFsX P Q x₁ η q K hist) ∂(dvrQFsMeasure n m ν K)) ≤ Δ₀ := by
    have := P.initGap_def x₁; linarith
  have hdiv := div_le_div_of_nonneg_right
    (show (η / 2) * S + (η / 2) * (1 - P.L * (1 + ω) * η) * Z ≤
        Δ₀ + (η / 2) * ∑ t ∈ Finset.range K, dvrQFsE P Q x₁ η q ν t by
      linarith [htele K]) (mul_pos (half_pos hη) hKpos).le
  rw [show ((η / 2) * S + (η / 2) * (1 - P.L * (1 + ω) * η) * Z) / ((η / 2) * (K : ℝ)) =
      uniformOutputExpectation K (dvrQFsMeasure n m ν K)
          (fun t hist ↦ ‖fsGlobalGrad P.gradComp (dvrQFsXAt P Q x₁ η q K t hist)‖ ^ 2) +
        (1 - P.L * (1 + ω) * η) * ((K : ℝ)⁻¹ * Z) by
        rw [uniformOutput_dvrQFs_gradSq_eq_avg P hQ hQ_meas x₁ η q]; field_simp [hη.ne', hKpos.ne']
        rfl,
      show (Δ₀ + (η / 2) * ∑ t ∈ Finset.range K, dvrQFsE P Q x₁ η q ν t) /
          ((η / 2) * (K : ℝ)) =
        2 * Δ₀ / (η * (K : ℝ)) + (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQFsE P Q x₁ η q ν t by
        field_simp [hη.ne', hKpos.ne']] at hdiv
  have havg := lemma_fs_tracking_q_average (ν := ν) P hQ hQ_meas x₁ η q K
  linarith

/-- Squared-gradient-norm bound of Theorem 8 (`\label{thm:fs-master-l2}`, Eqs. (38)–(39)) for
DVR-Q-FS: $\mathbb{E}\|\nabla f(x_\tau)\|_2^2 \le \frac{4 L \Delta_0 J_Q}{K}$. -/
theorem thm_fs_master_l2_sq (P : FiniteSumProblem n m d) (hL : 0 < P.L)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (q K : ℕ) [NeZero q] [NeZero K]
    (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n q (1 + ω)) q K t hist)‖ ^ 2) ≤
      4 * P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ) := by
  have ha : 0 < 1 + ω := by linarith [hQ.nonneg]
  have hq : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  set a : ℝ := 1 + ω
  set s : ℝ := Real.sqrt (((q : ℝ) - 1) / (n : ℝ))
  set JQ : ℝ := dvrQFsJQ n q a
  set η : ℝ := dvrQFsEta P.L n q a
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = ((q : ℝ) - 1) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (by linarith) hn.le)
  have h1s : 0 < 1 + s := by linarith
  have hJQ : 0 < JQ := dvrQFsJQ_pos n q ha
  have hη : 0 < η := dvrQFsEta_pos hL n q ha
  have hdesc := dvrQFs_descent_le (ν := ν) P hQ hQ_meas x₁ hη q K hΔ₀
  have hcoeff : 1 / 2 ≤ 1 - P.L * a * η - a ^ 2 * P.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (n : ℝ) := by
    have h1 : P.L * a * η = 1 / (2 * (1 + s)) := by
      dsimp only [η, JQ]; rw [dvrQFsEta_def, dvrQFsJQ_def]
      change P.L * a * (1 / (2 * P.L * (a * (1 + s)))) = 1 / (2 * (1 + s))
      field_simp [hL.ne', ha.ne', h1s.ne']
    have h2 : a ^ 2 * P.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (n : ℝ) = s ^ 2 / (4 * (1 + s) ^ 2) := by
      rw [show a ^ 2 * P.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (n : ℝ) =
            (P.L * a * η) ^ 2 * (((q : ℝ) - 1) / (n : ℝ)) by ring, h1, ← hs_sq]
      field_simp [h1s.ne']; ring
    rw [h1, h2]
    have hident : 1 - 1 / (2 * (1 + s)) - s ^ 2 / (4 * (1 + s) ^ 2) =
        3 / 4 - 1 / (4 * (1 + s) ^ 2) := by field_simp [h1s.ne']; ring
    have hfrac : 1 / (4 * (1 + s) ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; nlinarith
    linarith
  have havgZ : 0 ≤ (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrQFsZSq P Q x₁ η q ν t :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun t _ ↦ dvrQFsZSq_nonneg P Q x₁ η q ν t)
  have hrhs : 2 * Δ₀ / (η * (K : ℝ)) = 4 * P.L * Δ₀ * JQ / (K : ℝ) := by
    dsimp only [η]; rw [dvrQFsEta_def]; field_simp [hL.ne', hJQ.ne', hK.ne']; ring
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - P.L * a * η -
    a ^ 2 * P.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (n : ℝ)) havgZ]

/-- Gradient-norm bound of Theorem 8 (`\label{thm:fs-master-l2}`, Eqs. (38)–(39)) for DVR-Q-FS:
$\mathbb{E}\|\nabla f(x_\tau)\|_2 \le 2 \sqrt{L \Delta_0 J_Q / K}$. -/
theorem thm_fs_master_l2_norm (P : FiniteSumProblem n m d) (hL : 0 < P.L)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (q K : ℕ) [NeZero q] [NeZero K]
    (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n q (1 + ω)) q K t hist)‖) ≤
      2 * Real.sqrt (P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ)) := by
  have ha : 0 ≤ 1 + ω := by linarith [hQ.nonneg]
  have hΔ_nonneg : 0 ≤ Δ₀ := (P.initGap_nonneg x₁).trans hΔ₀
  have hJ : 0 ≤ dvrQFsJQ n q (1 + ω) := dvrQFsJQ_nonneg n q ha
  have hsq := thm_fs_master_l2_sq (ν := ν) P hL hQ hQ_meas x₁ q K hΔ₀
  have hcs := (uniformOutput_dvrQFs_gradNorm_le_sqrt_gradSq (ν := ν) (K := K) P hQ hQ_meas x₁
    (dvrQFsEta P.L n q (1 + ω)) q).trans (Real.sqrt_le_sqrt hsq)
  have hsqrt : Real.sqrt (4 * P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ)) =
      2 * Real.sqrt (P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ)) := by
    rw [show 4 * P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ) =
          (2 : ℝ) ^ 2 * (P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact hcs.trans_eq hsqrt

/-- Theorem 8 (`\label{thm:fs-master-l2}`, Eqs. (38)–(39)) for DVR-Q-FS: under Assumptions 2 and 3
with $a = 1 + \omega$, $J_Q = a (1 + \sqrt{(q - 1) / n})$, and $\eta = 1 / (2 L J_Q)$, an
independent uniform output iterate $\tau \in \{1, \ldots, K\}$ satisfies both
$\mathbb{E}\|\nabla f(x_\tau)\|_2^2 \le 4 L \Delta_0 J_Q / K$ and
$\mathbb{E}\|\nabla f(x_\tau)\|_2 \le 2 \sqrt{L \Delta_0 J_Q / K}$. -/
theorem thm_fs_master_l2 (P : FiniteSumProblem n m d) (hL : 0 < P.L)
    (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (q K : ℕ) [NeZero q] [NeZero K]
    (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n q (1 + ω)) q K t hist)‖ ^ 2) ≤
      4 * P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ) ∧
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n q (1 + ω)) q K t hist)‖) ≤
      2 * Real.sqrt (P.L * Δ₀ * dvrQFsJQ n q (1 + ω) / (K : ℝ)) :=
  ⟨thm_fs_master_l2_sq P hL hQ hQ_meas x₁ q K hΔ₀,
    thm_fs_master_l2_norm P hL hQ hQ_meas x₁ q K hΔ₀⟩
end MasterTheorem

/-! ### Target-Accuracy and Oracle-Complexity Corollary -/
/-- Target-accuracy iteration horizon $K = \max\{1, \lceil 4 L \Delta_0 J_Q / \epsilon^2 \rceil\}$
for DVR-Q-FS with $q = m$ (Corollary 9, Eq. (40)). -/
def dvrQFsHorizon (L Δ₀ : ℝ) (n m : ℕ) (a ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * L * Δ₀ * dvrQFsJQ n m a / ε ^ 2))
/-- Defining formula for `dvrQFsHorizon`. -/
theorem dvrQFsHorizon_def (L Δ₀ : ℝ) (n m : ℕ) (a ε : ℝ) :
    dvrQFsHorizon L Δ₀ n m a ε = max 1 (Nat.ceil (4 * L * Δ₀ * dvrQFsJQ n m a / ε ^ 2)) := by rfl
/-- The target-accuracy horizon `dvrQFsHorizon` is always at least `1`. -/
theorem one_le_dvrQFsHorizon (L Δ₀ : ℝ) (n m : ℕ) (a ε : ℝ) :
    1 ≤ dvrQFsHorizon L Δ₀ n m a ε := le_max_left 1 _
/-- `dvrQFsHorizon` is nonzero. -/
instance instNeZeroDvrQFsHorizon (L Δ₀ : ℝ) (n m : ℕ) (a ε : ℝ) :
    NeZero (dvrQFsHorizon L Δ₀ n m a ε) :=
  ⟨Nat.ne_of_gt (one_le_dvrQFsHorizon L Δ₀ n m a ε)⟩

/-- Explicit upper bound on the target-accuracy iteration horizon `dvrQFsHorizon`
(Corollary 9, Eq. (40)). -/
theorem dvrQFsHorizon_le {L Δ₀ a ε : ℝ} {n m : ℕ}
    (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε) :
    (dvrQFsHorizon L Δ₀ n m a ε : ℝ) ≤
      1 + (4 * a * L * Δ₀ / ε ^ 2) * (1 + Real.sqrt (((m : ℝ) - 1) / (n : ℝ))) := by
  set x : ℝ := 4 * L * Δ₀ * dvrQFsJQ n m a / ε ^ 2
  have hx : 0 ≤ x := by have hJ := dvrQFsJQ_nonneg n m ha; positivity
  have hK : (dvrQFsHorizon L Δ₀ n m a ε : ℝ) ≤ 1 + x := by
    rw [dvrQFsHorizon_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one hx).le.trans_eq (add_comm x 1))
  have hx_eq : x = (4 * a * L * Δ₀ / ε ^ 2) * (1 + Real.sqrt (((m : ℝ) - 1) / (n : ℝ))) := by
    dsimp only [x]; rw [dvrQFsJQ_def]; ring
  linarith

/-- Target-accuracy guarantee for DVR-Q-FS (Corollary 9, Eq. (40))
at any horizon $K \ge \mathrm{dvrQFsHorizon}(L, \Delta_0, n, m, 1 + \omega, \epsilon)$: with $q = m$
and $\eta = 1 / (2 L J_Q)$, both $\mathbb{E}\|\nabla f(x_\tau)\|_2^2 \le \epsilon^2$ and
$\mathbb{E}\|\nabla f(x_\tau)\|_2 \le \epsilon$. -/
theorem cor_fs_complexity_l2_accuracy_of_ge {n m d K : ℕ} [NeZero n] [NeZero m] [NeZero d]
    [NeZero K] {Ψ : Type*} [MeasurableSpace Ψ] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    {Δ₀ ε : ℝ} (hL : 0 < P.L) (hε : 0 < ε) (hΔ₀ : P.initGap x₁ ≤ Δ₀)
    (hK : dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε ≤ K) :
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n m (1 + ω)) m K t hist)‖ ^ 2) ≤ ε ^ 2 ∧
    uniformOutputExpectation K (dvrQFsMeasure n m ν K)
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n m (1 + ω)) m K t hist)‖) ≤ ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hK_ge : 4 * P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / ε ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 1 _).trans hK))
  have hbound : 4 * P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / (K : ℝ) ≤ ε ^ 2 := by
    rw [div_le_iff₀ hK_pos]; rw [div_le_iff₀ (sq_pos_of_pos hε)] at hK_ge; linarith
  have hmaster := thm_fs_master_l2 (ν := ν) P hL hQ hQ_meas x₁ m K hΔ₀
  refine ⟨hmaster.1.trans hbound, ?_⟩
  have hnorm : 2 * Real.sqrt (P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / (K : ℝ)) ≤ ε := by
    have heq : 2 * Real.sqrt (P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / (K : ℝ)) =
        Real.sqrt (4 * P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / (K : ℝ)) := by
      rw [show 4 * P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / (K : ℝ) =
            (2 : ℝ) ^ 2 * (P.L * Δ₀ * dvrQFsJQ n m (1 + ω) / (K : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]; exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq hε.le)
  exact hmaster.2.trans hnorm

/-- Corollary 9 (`\label{cor:fs-complexity-l2}`, Eq. (40)) accuracy guarantee for DVR-Q-FS at
$q = m$, $\eta = 1 / (2 L J_Q)$, and horizon `dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε`. -/
theorem cor_fs_complexity_l2_accuracy {n m d : ℕ} [NeZero n] [NeZero m] [NeZero d]
    {Ψ : Type*} [MeasurableSpace Ψ] {ν : Measure Ψ} [IsProbabilityMeasure ν]
    {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ω : ℝ}
    (P : FiniteSumProblem n m d) (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
    {Δ₀ ε : ℝ} (hL : 0 < P.L) (hε : 0 < ε) (hΔ₀ : P.initGap x₁ ≤ Δ₀) :
    uniformOutputExpectation (dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε)
        (dvrQFsMeasure n m ν (dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε))
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n m (1 + ω)) m
            (dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε) t hist)‖ ^ 2) ≤ ε ^ 2 ∧
    uniformOutputExpectation (dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε)
        (dvrQFsMeasure n m ν (dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε))
        (fun t hist ↦ ‖fsGlobalGrad P.gradComp
          (dvrQFsXAt P Q x₁ (dvrQFsEta P.L n m (1 + ω)) m
            (dvrQFsHorizon P.L Δ₀ n m (1 + ω) ε) t hist)‖) ≤ ε :=
  cor_fs_complexity_l2_accuracy_of_ge P hQ hQ_meas x₁ hL hε hΔ₀ le_rfl

/-- Total component-gradient complexity bound for DVR-Q-FS (Corollary 9, Eq. (41)):
$N_{\mathrm{grad}} \le 4 n m + \frac{12 a L \Delta_0}{\epsilon^2} (n + \sqrt{n m})$. -/
theorem dvrQFs_gradCount_le {L Δ₀ a ε : ℝ} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε) :
    (dvrFsGradCount n m (dvrQFsHorizon L Δ₀ n m a ε) m : ℝ) ≤
      4 * (n * m : ℝ) + (12 * a * L * Δ₀ / ε ^ 2) * ((n : ℝ) + Real.sqrt (n * m : ℝ)) := by
  have hcost := dvrFsGradCount_le (n := n) (one_le_dvrQFsHorizon L Δ₀ n m a ε) hm
  have hK_le := dvrQFsHorizon_le (L := L) (Δ₀ := Δ₀) (a := a) (n := n) (m := m) hL hΔ₀ ha hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_le_M : (n : ℝ) ≤ (n * m : ℝ) := by nlinarith
  have hsqrt_le : (n : ℝ) * Real.sqrt (((m : ℝ) - 1) / (n : ℝ)) ≤ Real.sqrt (n * m : ℝ) := by
    rw [show (n : ℝ) * Real.sqrt (((m : ℝ) - 1) / (n : ℝ)) =
          Real.sqrt ((n : ℝ) ^ 2 * (((m : ℝ) - 1) / (n : ℝ))) by
        rw [Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq hn_pos.le],
      show (n : ℝ) ^ 2 * (((m : ℝ) - 1) / (n : ℝ)) = (n : ℝ) * ((m : ℝ) - 1) by
        field_simp [hn_pos.ne']]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hmul_K := mul_le_mul_of_nonneg_left hK_le (by positivity : 0 ≤ 3 * (n : ℝ))
  have hprod_scaled := mul_le_mul_of_nonneg_left
    (by linarith : (n : ℝ) * (1 + Real.sqrt (((m : ℝ) - 1) / (n : ℝ))) ≤
      (n : ℝ) + Real.sqrt (n * m : ℝ))
    (by positivity : 0 ≤ 12 * a * L * Δ₀ / ε ^ 2)
  have halg : 3 * (n : ℝ) *
      (1 + (4 * a * L * Δ₀ / ε ^ 2) * (1 + Real.sqrt (((m : ℝ) - 1) / (n : ℝ)))) =
      3 * (n : ℝ) + (12 * a * L * Δ₀ / ε ^ 2) *
        ((n : ℝ) * (1 + Real.sqrt (((m : ℝ) - 1) / (n : ℝ)))) := by ring
  linarith

/-- Post-corollary worker-scaling specialization of `dvrQFs_gradCount_le`: when
$n \le C \sqrt{m}$, the total component-gradient complexity satisfies
$N_{\mathrm{grad}} \le 4 n m + \frac{12 (C + 1) a L \Delta_0 \sqrt{n m}}{\epsilon^2}$,
matching the centralized $O(M + a \sqrt{M} / \epsilon^2)$ benchmark. -/
theorem dvrQFs_gradCount_le_of_workers_le {L Δ₀ a ε : ℝ} (C : ℝ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε)
    (hC : 0 ≤ C) (hworkers : (n : ℝ) ≤ C * Real.sqrt (m : ℝ)) :
    (dvrFsGradCount n m (dvrQFsHorizon L Δ₀ n m a ε) m : ℝ) ≤
      4 * (n * m : ℝ) +
        (12 * (C + 1) * a * L * Δ₀ * Real.sqrt (n * m : ℝ)) / ε ^ 2 := by
  have hbase := dvrQFs_gradCount_le (L := L) (Δ₀ := Δ₀) (a := a) hn hm hL hΔ₀ ha hε
  have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hn_le : (n : ℝ) ≤ C * Real.sqrt (n * m : ℝ) := by
    have hmul : C * Real.sqrt (m : ℝ) ≤ C * (Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ)) := by
      have h1 : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) := by
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      exact mul_le_mul_of_nonneg_left h1 hC
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)] at hmul
    exact hworkers.trans hmul
  have hscaled := mul_le_mul_of_nonneg_left
    (by linarith : (n : ℝ) + Real.sqrt (n * m : ℝ) ≤ (C + 1) * Real.sqrt (n * m : ℝ))
    (by positivity : 0 ≤ 12 * a * L * Δ₀ / ε ^ 2)
  have halg : (12 * a * L * Δ₀ / ε ^ 2) * ((C + 1) * Real.sqrt (n * m : ℝ)) =
      (12 * (C + 1) * a * L * Δ₀ * Real.sqrt (n * m : ℝ)) / ε ^ 2 := by ring
  linarith

/-- Unit-constant specialization ($C = 1$) of `dvrQFs_gradCount_le_of_workers_le` for
$n \le \sqrt{m}$. -/
theorem dvrQFs_gradCount_le_of_workers_le_one {L Δ₀ a ε : ℝ} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hL : 0 ≤ L) (hΔ₀ : 0 ≤ Δ₀) (ha : 0 ≤ a) (hε : 0 < ε)
    (hworkers : (n : ℝ) ≤ Real.sqrt (m : ℝ)) :
    (dvrFsGradCount n m (dvrQFsHorizon L Δ₀ n m a ε) m : ℝ) ≤
      4 * (n * m : ℝ) +
        (24 * a * L * Δ₀ * Real.sqrt (n * m : ℝ)) / ε ^ 2 := by
  have h := dvrQFs_gradCount_le_of_workers_le 1 hn hm hL hΔ₀ ha hε zero_le_one
    (by simpa [one_mul] using hworkers)
  exact h.trans_eq (by ring)

/-! ### Genuine Non-Degenerate Intended-Domain Witnesses -/
/-- Intended-domain witness instantiating `thm_fs_master_l2` and `cor_fs_complexity_l2_accuracy`
directly on `heterogeneousFiniteSumProblem` paired with `Optimization.rademacherCompressor`
($\omega = 1$, $a = 2$). -/
theorem dvrQFs_witness_concrete_rademacher {ε : ℝ} (hε : 0 < ε) (q K : ℕ) [NeZero q] [NeZero K] :
    let P := heterogeneousFiniteSumProblem
    let Q := Optimization.rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
    let ν := Optimization.fairCoinMeasure
    let Δ₀ := P.initGap basis0
    let Kε := dvrQFsHorizon P.L Δ₀ 2 2 2 ε
    P.gradComp 0 0 basis0 ≠ P.gradComp 0 1 basis0 ∧
      0 < Δ₀ ∧
      (uniformOutputExpectation K (dvrQFsMeasure 2 2 ν K)
          (fun t hist ↦ ‖fsGlobalGrad P.gradComp
            (dvrQFsXAt P Q basis0 (dvrQFsEta P.L 2 q 2) q K t hist)‖ ^ 2) ≤
        4 * P.L * Δ₀ * dvrQFsJQ 2 q 2 / (K : ℝ)) ∧
      (uniformOutputExpectation K (dvrQFsMeasure 2 2 ν K)
          (fun t hist ↦ ‖fsGlobalGrad P.gradComp
            (dvrQFsXAt P Q basis0 (dvrQFsEta P.L 2 q 2) q K t hist)‖) ≤
        2 * Real.sqrt (P.L * Δ₀ * dvrQFsJQ 2 q 2 / (K : ℝ))) ∧
      (uniformOutputExpectation Kε (dvrQFsMeasure 2 2 ν Kε)
          (fun t hist ↦ ‖fsGlobalGrad P.gradComp
            (dvrQFsXAt P Q basis0 (dvrQFsEta P.L 2 2 2) 2 Kε t hist)‖ ^ 2) ≤ ε ^ 2) ∧
      (uniformOutputExpectation Kε (dvrQFsMeasure 2 2 ν Kε)
          (fun t hist ↦ ‖fsGlobalGrad P.gradComp
            (dvrQFsXAt P Q basis0 (dvrQFsEta P.L 2 2 2) 2 Kε t hist)‖) ≤ ε) := by
  have hQ := Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hQm :=
    Optimization.stronglyMeasurable_uncurry_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hgap : 0 < heterogeneousFiniteSumProblem.initGap basis0 := by
    rw [heterogeneousFiniteSumProblem_initGap]; norm_num
  have ha : (1 : ℝ) + 1 = 2 := by norm_num
  have hmaster := thm_fs_master_l2 (ν := Optimization.fairCoinMeasure)
    heterogeneousFiniteSumProblem heterogeneousFiniteSumProblem_L_pos hQ hQm basis0 q K le_rfl
  have hcor := cor_fs_complexity_l2_accuracy (ν := Optimization.fairCoinMeasure)
    heterogeneousFiniteSumProblem hQ hQm basis0 heterogeneousFiniteSumProblem_L_pos hε le_rfl
  rw [ha] at hmaster hcor
  exact ⟨heterogeneousFiniteSumProblem_heterogeneous, hgap,
    hmaster.1, hmaster.2, hcor.1, hcor.2⟩

/-- Intended-domain instantiation of `dvrQFs_descent_le` directly on `heterogeneousFiniteSumProblem`
paired with `Optimization.rademacherCompressor` ($\omega = 1$, $a = 2$). -/
theorem dvrQFs_witness_heterogeneous_descent {η : ℝ} (hη : 0 < η) (q K : ℕ) [NeZero q] [NeZero K] :
    0 < heterogeneousFiniteSumProblem.initGap basis0 ∧
      uniformOutputExpectation K (dvrQFsMeasure 2 2 Optimization.fairCoinMeasure K)
          (fun t hist ↦ ‖fsGlobalGrad heterogeneousFiniteSumProblem.gradComp
            (dvrQFsXAt heterogeneousFiniteSumProblem Optimization.rademacherCompressor basis0
              η q K t hist)‖ ^ 2) +
        (1 - heterogeneousFiniteSumProblem.L * 2 * η -
          2 ^ 2 * heterogeneousFiniteSumProblem.L ^ 2 * η ^ 2 * ((q : ℝ) - 1) / (2 : ℝ)) *
          ((K : ℝ)⁻¹ * ∑ t ∈ Finset.range K,
            dvrQFsZSq heterogeneousFiniteSumProblem Optimization.rademacherCompressor basis0
              η q Optimization.fairCoinMeasure t) ≤
        2 * (1 / 2) / (η * (K : ℝ)) := by
  have hQ := Optimization.isUnbiasedCompressor_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hQm :=
    Optimization.stronglyMeasurable_uncurry_rademacherCompressor (H := EuclideanSpace ℝ (Fin 2))
  have hdesc := dvrQFs_descent_le (ν := Optimization.fairCoinMeasure)
    heterogeneousFiniteSumProblem hQ hQm basis0 hη q K
    (le_of_eq heterogeneousFiniteSumProblem_initGap)
  have ha : (1 : ℝ) + 1 = 2 := by norm_num
  rw [ha] at hdesc
  exact ⟨by rw [heterogeneousFiniteSumProblem_initGap]; norm_num, hdesc⟩

end Papers.arxiv_2609_18656

end
