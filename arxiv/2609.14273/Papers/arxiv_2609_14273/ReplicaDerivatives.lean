module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14273.Model

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Edge Replica Derivatives, Relative Bounds, and Gaussian Moments

Formalizes Section 2.1 of Pei (`arXiv:2609.14273`), establishing Chen's single-edge replica
differentiation identity $g_e^{(k)}(x) = a^k \langle A P_{r,k} \rangle_x$, Talagrand's relative
derivative and Gibbs density ratio estimates for nonnegative observables, Taylor remainder bounds at
zero, and low-order standard Gaussian moments.

## Main declarations

* `Papers.arxiv_2609_14273.replicaDerivativePoly`: replica derivative polynomial $P_{r,k}(b)$.
* `Papers.arxiv_2609_14273.replicaDerivativeBound`: derivative bound constant
  $D_{r,k} = 2^k r(r+1)\cdots(r+k-1)$.
* `Papers.arxiv_2609_14273.singleEdgeExpect`,
  `Papers.arxiv_2609_14273.iteratedDeriv_singleEdgeExpect`: single-edge expectation $g_e(x)$ and
  its $k$-th derivative identity.
* `Papers.arxiv_2609_14273.abs_iteratedDeriv_singleEdgeExpect_le_self`,
  `Papers.arxiv_2609_14273.singleEdgeExpect_le_exp_mul`: relative derivative and Gibbs density
  comparison bounds for nonnegative observables.

## Source correspondence

* `sk-note.tex`:
  - `\label{eq:polynomial}` (lines 240--246): `replicaDerivativePoly`, `replicaDerivativeBound`.
  - `\label{eq:derivatives}` (lines 249--252): `iteratedDeriv_singleEdgeExpect`,
    `abs_replicaDerivativePoly_le`.
  - `\label{eq:relative-derivative}` (lines 256--260):
    `abs_iteratedDeriv_singleEdgeExpect_le_self`, `singleEdgeExpect_le_exp_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

/-- Single-edge spin product $b_e(\sigma) = \sigma_i \sigma_j \in \{-1, 1\}$ for $e = \{i, j\}$. -/
noncomputable def edgeSpinProd {N : ℕ} (e : Edge N) (σ : SpinConfig N) : ℝ :=
  isingSpin (σ e.1.1) * isingSpin (σ e.1.2)

lemma edgeSpinProd_def {N : ℕ} (e : Edge N) (σ : SpinConfig N) :
    edgeSpinProd e σ = isingSpin (σ e.1.1) * isingSpin (σ e.1.2) := rfl

@[simp]
theorem edgeSpinProd_sq {N : ℕ} (e : Edge N) (σ : SpinConfig N) :
    edgeSpinProd e σ ^ 2 = 1 := by
  rw [edgeSpinProd_def, mul_pow, isingSpin_sq, isingSpin_sq, one_mul]

theorem abs_edgeSpinProd_le_one {N : ℕ} (e : Edge N) (σ : SpinConfig N) :
    |edgeSpinProd e σ| ≤ 1 := by
  rw [edgeSpinProd_def, abs_mul, abs_isingSpin, abs_isingSpin, mul_one]

/-- Replica derivative polynomial
$P_{r,k}(b) = \prod_{j=0}^{k-1} \left(\sum_{\ell=1}^{r+j} b_\ell - (r+j) b_{r+j+1}\right)$
(written with 0-indexed coordinates $b_0, \ldots, b_{r+k-1}$). -/
def replicaDerivativePoly (r k : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, ((∑ ℓ ∈ Finset.range (r + j), b ℓ) - ((r + j : ℕ) : ℝ) * b (r + j))

lemma replicaDerivativePoly_def (r k : ℕ) (b : ℕ → ℝ) :
    replicaDerivativePoly r k b =
      ∏ j ∈ Finset.range k,
        ((∑ ℓ ∈ Finset.range (r + j), b ℓ) - ((r + j : ℕ) : ℝ) * b (r + j)) := rfl

@[simp]
theorem replicaDerivativePoly_zero (r : ℕ) (b : ℕ → ℝ) :
    replicaDerivativePoly r 0 b = 1 := by
  simp [replicaDerivativePoly_def]

theorem replicaDerivativePoly_succ (r k : ℕ) (b : ℕ → ℝ) :
    replicaDerivativePoly r (k + 1) b =
      replicaDerivativePoly r k b *
        ((∑ ℓ ∈ Finset.range (r + k), b ℓ) - ((r + k : ℕ) : ℝ) * b (r + k)) := by
  simp [replicaDerivativePoly_def, Finset.prod_range_succ]

theorem replicaDerivativePoly_congr {r k : ℕ} {b₁ b₂ : ℕ → ℝ}
    (hb : ∀ m < r + k, b₁ m = b₂ m) :
    replicaDerivativePoly r k b₁ = replicaDerivativePoly r k b₂ := by
  rw [replicaDerivativePoly_def, replicaDerivativePoly_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsum : ∑ ℓ ∈ Finset.range (r + j), b₁ ℓ = ∑ ℓ ∈ Finset.range (r + j), b₂ ℓ :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ hb ℓ (by
      rw [Finset.mem_range] at hℓ
      omega)
  rw [hsum, hb (r + j) (by omega)]

/-- Replica derivative bound constant $D_{r,k} = 2^k r(r+1)\cdots(r+k-1)$. -/
def replicaDerivativeBound (r k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * ∏ j ∈ Finset.range k, ((r + j : ℕ) : ℝ)

lemma replicaDerivativeBound_def (r k : ℕ) :
    replicaDerivativeBound r k = (2 : ℝ) ^ k * ∏ j ∈ Finset.range k, ((r + j : ℕ) : ℝ) := rfl

@[simp]
theorem replicaDerivativeBound_zero (r : ℕ) :
    replicaDerivativeBound r 0 = 1 := by
  simp [replicaDerivativeBound_def]

theorem replicaDerivativeBound_succ (r k : ℕ) :
    replicaDerivativeBound r (k + 1) =
      replicaDerivativeBound r k * (2 * ((r + k : ℕ) : ℝ)) := by
  simp only [replicaDerivativeBound_def, pow_succ, Finset.prod_range_succ]
  ring

theorem replicaDerivativeBound_nonneg (r k : ℕ) :
    0 ≤ replicaDerivativeBound r k := by
  rw [replicaDerivativeBound_def]
  positivity

/-- Uniform supremum bound $|P_{r,k}(b)| \le D_{r,k}$ whenever $|b_m| \le 1$ for $m < r + k$. -/
theorem abs_replicaDerivativePoly_le {r k : ℕ} {b : ℕ → ℝ}
    (hb : ∀ m < r + k, |b m| ≤ 1) :
    |replicaDerivativePoly r k b| ≤ replicaDerivativeBound r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [replicaDerivativePoly_succ, replicaDerivativeBound_succ, abs_mul]
    have h1 : |replicaDerivativePoly r k b| ≤ replicaDerivativeBound r k :=
      ih fun m hm ↦ hb m (Nat.lt_succ_of_lt hm)
    have h2 : |(∑ ℓ ∈ Finset.range (r + k), b ℓ) - ((r + k : ℕ) : ℝ) * b (r + k)| ≤
        2 * ((r + k : ℕ) : ℝ) := by
      calc |(∑ ℓ ∈ Finset.range (r + k), b ℓ) - ((r + k : ℕ) : ℝ) * b (r + k)|
          ≤ |∑ ℓ ∈ Finset.range (r + k), b ℓ| + |((r + k : ℕ) : ℝ) * b (r + k)| :=
            abs_sub _ _
        _ ≤ (∑ ℓ ∈ Finset.range (r + k), |b ℓ|) + ((r + k : ℕ) : ℝ) * |b (r + k)| := by
            rw [abs_mul, Nat.abs_cast]
            exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
        _ ≤ (∑ _ ∈ Finset.range (r + k), (1 : ℝ)) + ((r + k : ℕ) : ℝ) * 1 := by
            refine add_le_add (Finset.sum_le_sum fun ℓ hℓ ↦ ?_) ?_
            · rw [Finset.mem_range] at hℓ
              exact hb ℓ (Nat.lt_succ_of_lt hℓ)
            · exact mul_le_mul_of_nonneg_left (hb (r + k) (Nat.lt_succ_self _))
                (Nat.cast_nonneg _)
        _ = 2 * ((r + k : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            ring
    exact mul_le_mul h1 h2 (abs_nonneg _) (replicaDerivativeBound_nonneg r k)

/-- Coupling configuration with edge `e` updated to value `x`. -/
def singleEdgeCoupling {N : ℕ} (J : Coupling N) (e : Edge N) (x : ℝ) : Coupling N :=
  Function.update J e x

lemma singleEdgeCoupling_def {N : ℕ} (J : Coupling N) (e : Edge N) (x : ℝ) :
    singleEdgeCoupling J e x = Function.update J e x := rfl

/-- Single-edge expectation $g_e(x) = \langle A \rangle_{J^{(e \mapsto x)}}$ with coupling $e$ set
to $x$ and all other couplings fixed. -/
noncomputable def singleEdgeExpect (N r : ℕ) (J : Coupling N) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) (x : ℝ) : ℝ :=
  replicaExpect N r (singleEdgeCoupling J e x) A

lemma singleEdgeExpect_def (N r : ℕ) (J : Coupling N) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) (x : ℝ) :
    singleEdgeExpect N r J e A x = replicaExpect N r (singleEdgeCoupling J e x) A := rfl

theorem hasDerivAt_skHamiltonian_singleEdge (N : ℕ) (J : Coupling N) (e : Edge N)
    (σ : SpinConfig N) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ skHamiltonian N (singleEdgeCoupling J e y) σ)
      ((Real.sqrt N)⁻¹ * edgeSpinProd e σ) x := by
  let c : ℝ := (Real.sqrt N)⁻¹ * edgeSpinProd e σ
  let d : ℝ := (Real.sqrt N)⁻¹ * ∑ e' ∈ Finset.univ.erase e,
    J e' * isingSpin (σ e'.1.1) * isingSpin (σ e'.1.2)
  have hlin : (fun y : ℝ ↦ skHamiltonian N (singleEdgeCoupling J e y) σ) =
      fun y : ℝ ↦ c * y + d := by
    ext y
    rw [skHamiltonian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    simp only [singleEdgeCoupling_def, Function.update_self, edgeSpinProd_def, mul_add, c, d]
    congr 1
    · ring
    · congr 1
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [hlin]
  simpa using ((hasDerivAt_id x).const_mul c).add_const d

theorem hasDerivAt_skPartition_singleEdge (N : ℕ) (J : Coupling N) (e : Edge N) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ skPartition N (singleEdgeCoupling J e y))
      (skPartition N (singleEdgeCoupling J e x) * (Real.sqrt N)⁻¹ *
        ∑ τ : SpinConfig N, edgeSpinProd e τ * skGibbsWeight N (singleEdgeCoupling J e x) τ) x := by
  have hsum : HasDerivAt (fun y : ℝ ↦ skPartition N (singleEdgeCoupling J e y))
      (∑ τ : SpinConfig N, Real.exp (skHamiltonian N (singleEdgeCoupling J e x) τ) *
        ((Real.sqrt N)⁻¹ * edgeSpinProd e τ)) x := by
    simp_rw [skPartition_def]
    exact HasDerivAt.fun_sum fun τ _ ↦ (hasDerivAt_skHamiltonian_singleEdge N J e τ x).exp
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [skGibbsWeight_def]
  have hZ : skPartition N (singleEdgeCoupling J e x) ≠ 0 := (skPartition_pos N _).ne'
  field_simp [hZ]

theorem hasDerivAt_skGibbsWeight_singleEdge (N : ℕ) (J : Coupling N) (e : Edge N)
    (σ : SpinConfig N) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ skGibbsWeight N (singleEdgeCoupling J e y) σ)
      ((Real.sqrt N)⁻¹ * skGibbsWeight N (singleEdgeCoupling J e x) σ *
        (edgeSpinProd e σ -
          ∑ τ : SpinConfig N,
            edgeSpinProd e τ * skGibbsWeight N (singleEdgeCoupling J e x) τ)) x := by
  have hnum := (hasDerivAt_skHamiltonian_singleEdge N J e σ x).exp
  have hden := hasDerivAt_skPartition_singleEdge N J e x
  have hZ : skPartition N (singleEdgeCoupling J e x) ≠ 0 := (skPartition_pos N _).ne'
  have hquot : HasDerivAt (fun y : ℝ ↦ skGibbsWeight N (singleEdgeCoupling J e y) σ)
      (((Real.exp (skHamiltonian N (singleEdgeCoupling J e x) σ) *
          ((Real.sqrt N)⁻¹ * edgeSpinProd e σ)) *
          skPartition N (singleEdgeCoupling J e x) -
        Real.exp (skHamiltonian N (singleEdgeCoupling J e x) σ) *
          (skPartition N (singleEdgeCoupling J e x) * (Real.sqrt N)⁻¹ *
            ∑ τ : SpinConfig N,
              edgeSpinProd e τ * skGibbsWeight N (singleEdgeCoupling J e x) τ)) /
        skPartition N (singleEdgeCoupling J e x) ^ 2) x := by
    simp_rw [skGibbsWeight_def]
    exact hnum.div hden hZ
  refine hquot.congr_deriv ?_
  rw [skGibbsWeight_def]
  field_simp [hZ]

private theorem contDiff_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using contDiff_const
  | @insert a s ha ih =>
    have hprod : (fun y : ℝ ↦ ∏ i ∈ insert a s, f i y) =
        fun y : ℝ ↦ f a y * ∏ i ∈ s, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem contDiff_singleEdgeExpect (N r : ℕ) (J : Coupling N) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) :
    ContDiff ℝ ⊤ (singleEdgeExpect N r J e A) := by
  have hfn : singleEdgeExpect N r J e A =
      fun y : ℝ ↦ ∑ σ : Fin r → SpinConfig N, A σ *
        ∏ ℓ : Fin r,
          Real.exp (skHamiltonian N (singleEdgeCoupling J e y) (σ ℓ)) /
            ∑ τ : SpinConfig N, Real.exp (skHamiltonian N (singleEdgeCoupling J e y) τ) := by
    ext y
    simp only [singleEdgeExpect_def, replicaExpect_def, skGibbsWeight_def, skPartition_def]
  rw [hfn]
  have hexp : ∀ τ : SpinConfig N,
      ContDiff ℝ ⊤ (fun y : ℝ ↦ Real.exp (skHamiltonian N (singleEdgeCoupling J e y) τ)) :=
    fun τ ↦ by
      have hlin : (fun y : ℝ ↦ skHamiltonian N (singleEdgeCoupling J e y) τ) =
          fun y : ℝ ↦ (Real.sqrt N)⁻¹ * edgeSpinProd e τ * y +
            (Real.sqrt N)⁻¹ * ∑ e' ∈ Finset.univ.erase e,
              J e' * isingSpin (τ e'.1.1) * isingSpin (τ e'.1.2) := by
        ext y
        rw [skHamiltonian_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
        simp only [singleEdgeCoupling_def, Function.update_self, edgeSpinProd_def, mul_add]
        congr 1
        · ring
        · congr 1
          refine Finset.sum_congr rfl fun e' he' ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
      refine ContDiff.exp ?_
      rw [hlin]
      exact (contDiff_const.mul contDiff_id).add contDiff_const
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_finset_prod Finset.univ _ fun ℓ _ ↦ ?_)
  exact (hexp (σ ℓ)).div (ContDiff.sum fun τ _ ↦ hexp τ) fun y ↦ (skPartition_pos N _).ne'

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y : ℝ ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun y : ℝ ↦ ∏ i ∈ insert a s, f i y) =
        fun y : ℝ ↦ f a y * ∏ i ∈ s, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hprod]
    refine (hfa.mul hfs).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
    have herase : (insert a s).erase i = insert a (s.erase i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hji, rfl | hjs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hji, hjs⟩
      · rintro (rfl | ⟨hji, hjs⟩)
        · exact ⟨hne.symm, Or.inl rfl⟩
        · exact ⟨hji, Or.inr hjs⟩
    rw [herase, Finset.prod_insert (by simp [ha])]
    ring

/-- First derivative of `singleEdgeExpect` with respect to coupling $e$. -/
theorem hasDerivAt_singleEdgeExpect (N m : ℕ) (J : Coupling N) (e : Edge N)
    (B : (Fin m → SpinConfig N) → ℝ) (x : ℝ) :
    HasDerivAt (singleEdgeExpect N m J e B)
      ((Real.sqrt N)⁻¹ *
        replicaExpect N (m + 1) (singleEdgeCoupling J e x) fun σ ↦
          B (Fin.init σ) *
            ((∑ ℓ : Fin m, edgeSpinProd e (σ (Fin.castSucc ℓ))) -
              (m : ℝ) * edgeSpinProd e (σ (Fin.last m)))) x := by
  let w : SpinConfig N → ℝ := skGibbsWeight N (singleEdgeCoupling J e x)
  let b : SpinConfig N → ℝ := edgeSpinProd e
  let μb : ℝ := ∑ τ : SpinConfig N, b τ * w τ
  have hprod : ∀ σ : Fin m → SpinConfig N,
      HasDerivAt (fun y : ℝ ↦ ∏ ℓ : Fin m, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ))
        ((Real.sqrt N)⁻¹ * (∏ ℓ : Fin m, w (σ ℓ)) *
          ((∑ ℓ : Fin m, b (σ ℓ)) - (m : ℝ) * μb)) x := fun σ ↦ by
    have h1 := hasDerivAt_finset_prod Finset.univ
      (fun (ℓ : Fin m) (y : ℝ) ↦ skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ))
      (fun ℓ : Fin m ↦ (Real.sqrt N)⁻¹ * w (σ ℓ) * (b (σ ℓ) - μb)) x
      fun ℓ _ ↦ hasDerivAt_skGibbsWeight_singleEdge N J e (σ ℓ) x
    refine h1.congr_deriv ?_
    have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Fin m)),
        ((Real.sqrt N)⁻¹ * w (σ ℓ) * (b (σ ℓ) - μb)) *
          ∏ j ∈ Finset.univ.erase ℓ, w (σ j) =
        (Real.sqrt N)⁻¹ * (∏ j : Fin m, w (σ j)) * (b (σ ℓ) - μb) := fun ℓ hℓ ↦ by
      have hmul : w (σ ℓ) * ∏ j ∈ Finset.univ.erase ℓ, w (σ j) = ∏ j : Fin m, w (σ j) :=
        Finset.mul_prod_erase Finset.univ (fun j ↦ w (σ j)) hℓ
      calc ((Real.sqrt N)⁻¹ * w (σ ℓ) * (b (σ ℓ) - μb)) *
              ∏ j ∈ Finset.univ.erase ℓ, w (σ j)
          = (Real.sqrt N)⁻¹ * (w (σ ℓ) * ∏ j ∈ Finset.univ.erase ℓ, w (σ j)) *
              (b (σ ℓ) - μb) := by ring
        _ = (Real.sqrt N)⁻¹ * (∏ j : Fin m, w (σ j)) * (b (σ ℓ) - μb) := by rw [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : HasDerivAt (singleEdgeExpect N m J e B)
      (∑ σ : Fin m → SpinConfig N,
        B σ * ((Real.sqrt N)⁻¹ * (∏ ℓ : Fin m, w (σ ℓ)) *
          ((∑ ℓ : Fin m, b (σ ℓ)) - (m : ℝ) * μb))) x := by
    have hfn : singleEdgeExpect N m J e B =
        fun y : ℝ ↦ ∑ σ : Fin m → SpinConfig N,
          B σ * ∏ ℓ : Fin m, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ) := by
      ext y
      simp only [singleEdgeExpect_def, replicaExpect_def]
    rw [hfn]
    exact HasDerivAt.fun_sum fun σ _ ↦ (hprod σ).const_mul (B σ)
  refine hsum.congr_deriv ?_
  rw [replicaExpect_def,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ SpinConfig N))
      (fun σ ↦ (B (Fin.init σ) *
        ((∑ ℓ : Fin m, edgeSpinProd e (σ (Fin.castSucc ℓ))) -
          (m : ℝ) * edgeSpinProd e (σ (Fin.last m)))) *
        ∏ ℓ : Fin (m + 1), skGibbsWeight N (singleEdgeCoupling J e x) (σ ℓ)),
    Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.init_snoc, Fin.snoc_castSucc,
    Fin.snoc_last]
  have hsumw : ∑ τ : SpinConfig N, w τ = 1 := sum_skGibbsWeight N _
  have hrew : ∀ σ : Fin m → SpinConfig N,
      ∑ τ : SpinConfig N,
        (B σ * ((∑ ℓ : Fin m, b (σ ℓ)) - (m : ℝ) * b τ)) *
          ((∏ ℓ : Fin m, w (σ ℓ)) * w τ) =
      B σ * (∏ ℓ : Fin m, w (σ ℓ)) * ((∑ ℓ : Fin m, b (σ ℓ)) - (m : ℝ) * μb) := fun σ ↦ by
    calc ∑ τ : SpinConfig N,
            (B σ * ((∑ ℓ : Fin m, b (σ ℓ)) - (m : ℝ) * b τ)) *
              ((∏ ℓ : Fin m, w (σ ℓ)) * w τ)
        = B σ * (∏ ℓ : Fin m, w (σ ℓ)) *
            ∑ τ : SpinConfig N, ((∑ ℓ : Fin m, b (σ ℓ)) * w τ - (m : ℝ) * (b τ * w τ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          ring
      _ = B σ * (∏ ℓ : Fin m, w (σ ℓ)) *
            ((∑ ℓ : Fin m, b (σ ℓ)) * (∑ τ : SpinConfig N, w τ) -
              (m : ℝ) * ∑ τ : SpinConfig N, b τ * w τ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = B σ * (∏ ℓ : Fin m, w (σ ℓ)) * ((∑ ℓ : Fin m, b (σ ℓ)) - (m : ℝ) * μb) := by
          rw [hsumw, mul_one]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hrew σ]
  dsimp only [w, μb]
  ring

/-- Chen's replica differentiation identity:
$g_e^{(k)}(x) = a^k \langle A P_{r,k} \rangle_x$ with $a = N^{-1/2}$. -/
theorem iteratedDeriv_singleEdgeExpect (N r k : ℕ) (J : Coupling N) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) (x : ℝ) :
    iteratedDeriv k (singleEdgeExpect N r J e A) x =
      ((Real.sqrt N)⁻¹) ^ k *
        replicaExpect N (r + k) (singleEdgeCoupling J e x) fun σ ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
            replicaDerivativePoly r k fun m ↦
              if hm : m < r + k then edgeSpinProd e (σ ⟨m, hm⟩) else 0 := by
  induction k generalizing x with
  | zero =>
    simp [iteratedDeriv_zero, singleEdgeExpect_def, replicaExpect_def]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    let B : (Fin (r + k) → SpinConfig N) → ℝ := fun τ ↦
      A (fun ℓ ↦ τ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
        replicaDerivativePoly r k fun m ↦
          if hm : m < r + k then edgeSpinProd e (τ ⟨m, hm⟩) else 0
    have hfn : iteratedDeriv k (singleEdgeExpect N r J e A) =
        fun y : ℝ ↦ ((Real.sqrt N)⁻¹) ^ k * singleEdgeExpect N (r + k) J e B y := by
      ext y
      exact ih y
    rw [hfn, deriv_const_mul _ ((hasDerivAt_singleEdgeExpect N (r + k) J e B x).differentiableAt),
      (hasDerivAt_singleEdgeExpect N (r + k) J e B x).deriv, ← mul_assoc, ← pow_succ]
    congr 1
    rw [replicaExpect_def, replicaExpect_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    have hpoly : replicaDerivativePoly r k
        (fun m ↦ if hm : m < r + k then edgeSpinProd e ((Fin.init σ) ⟨m, hm⟩) else 0) =
        replicaDerivativePoly r k
          (fun m ↦ if hm : m < r + (k + 1) then edgeSpinProd e (σ ⟨m, hm⟩) else 0) := by
      refine replicaDerivativePoly_congr fun m hm ↦ ?_
      have hm' : m < r + (k + 1) := Nat.lt_succ_of_lt hm
      simp [hm, hm', Fin.init_def]
    have hsum : ∑ ℓ : Fin (r + k), edgeSpinProd e (σ (Fin.castSucc ℓ)) =
        ∑ ℓ ∈ Finset.range (r + k),
          if hm : ℓ < r + (k + 1) then edgeSpinProd e (σ ⟨ℓ, hm⟩) else 0 := by
      have hcast : ∀ ℓ : Fin (r + k),
          edgeSpinProd e (σ (Fin.castSucc ℓ)) =
            if hm : ℓ.1 < r + (k + 1) then edgeSpinProd e (σ ⟨ℓ.1, hm⟩) else 0 := fun ℓ ↦ by
        have hl : ℓ.1 < r + (k + 1) := Nat.lt_succ_of_lt ℓ.2
        have hidx : ℓ.castSucc = ⟨ℓ.1, hl⟩ := rfl
        simp [hl, hidx]
      simp_rw [hcast]
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        if hm : i < r + (k + 1) then edgeSpinProd e (σ ⟨i, hm⟩) else 0) (r + k)
    have hlast : edgeSpinProd e (σ (Fin.last (r + k))) =
        if hm : r + k < r + (k + 1) then edgeSpinProd e (σ ⟨r + k, hm⟩) else 0 := by
      have hk' : r + k < r + (k + 1) := Nat.lt_succ_self _
      have hlast_idx : Fin.last (r + k) = ⟨r + k, hk'⟩ := rfl
      simp [hk', hlast_idx]
    dsimp only [B]
    rw [hpoly, hsum, hlast, replicaDerivativePoly_succ]
    simp only [Fin.init_def, Fin.castSucc_mk]
    ring

/-- Relative derivative bound (`\label{eq:relative-derivative}` part 1):
for $A \ge 0$, $|g_e^{(k)}(x)| \le a^k D_{r,k} g_e(x)$. -/
theorem abs_iteratedDeriv_singleEdgeExpect_le_self {N r : ℕ} (k : ℕ) (J : Coupling N)
    (e : Edge N) {A : (Fin r → SpinConfig N) → ℝ} (hA : ∀ σ, 0 ≤ A σ) (x : ℝ) :
    |iteratedDeriv k (singleEdgeExpect N r J e A) x| ≤
      ((Real.sqrt N)⁻¹) ^ k * replicaDerivativeBound r k * singleEdgeExpect N r J e A x := by
  rw [iteratedDeriv_singleEdgeExpect, abs_mul, abs_of_nonneg (by positivity)]
  have hexp :
      |replicaExpect N (r + k) (singleEdgeCoupling J e x) fun σ ↦
        A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
          replicaDerivativePoly r k fun m ↦
            if hm : m < r + k then edgeSpinProd e (σ ⟨m, hm⟩) else 0| ≤
      replicaDerivativeBound r k * singleEdgeExpect N r J e A x := by
    calc |replicaExpect N (r + k) (singleEdgeCoupling J e x) _|
        ≤ replicaExpect N (r + k) (singleEdgeCoupling J e x) fun σ ↦
            |A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
              replicaDerivativePoly r k fun m ↦
                if hm : m < r + k then edgeSpinProd e (σ ⟨m, hm⟩) else 0| := by
          rw [replicaExpect_def, replicaExpect_def]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
          rw [abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ (skGibbsWeight_pos N _ (σ ℓ)).le)]
      _ ≤ replicaExpect N (r + k) (singleEdgeCoupling J e x) fun σ ↦
            replicaDerivativeBound r k * A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) := by
          refine replicaExpect_mono fun σ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hA _), mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (hA _)
          refine abs_replicaDerivativePoly_le fun m hm ↦ ?_
          simp only [hm, ↓reduceDIte]
          exact abs_edgeSpinProd_le_one e _
      _ = replicaDerivativeBound r k *
            replicaExpect N (r + k) (singleEdgeCoupling J e x) fun σ ↦
              A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) :=
          replicaExpect_smul N (r + k) _ _ _
      _ = replicaDerivativeBound r k * singleEdgeExpect N r J e A x := by
          congr 1
          rw [singleEdgeExpect_def, replicaExpect_def, replicaExpect_def]
          let eSplit : (Fin (r + k) → SpinConfig N) ≃
              (Fin r → SpinConfig N) × (Fin k → SpinConfig N) :=
            { toFun := fun σ ↦
                (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩,
                 fun ℓ ↦ σ ⟨r + ℓ.1, Nat.add_lt_add_left ℓ.2 r⟩)
              invFun := fun p ↦ Fin.addCases p.1 p.2
              left_inv := fun σ ↦ by
                ext i
                by_cases hi : i.1 < r
                · simp [Fin.addCases, hi]
                · have hge : r ≤ i.1 := Nat.not_lt.mp hi
                  have hsub : r + (i.1 - r) = i.1 := Nat.add_sub_of_le hge
                  have heq :
                      (⟨r + (i.1 - r), Nat.add_lt_add_left (by omega) r⟩ : Fin (r + k)) = i :=
                    Fin.ext hsub
                  simp [Fin.addCases, hi, heq]
              right_inv := fun p ↦ by
                ext ℓ <;> simp [Fin.addCases] }
          rw [← eSplit.symm.sum_comp
            (fun σ ↦ A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
              ∏ ℓ : Fin (r + k), skGibbsWeight N (singleEdgeCoupling J e x) (σ ℓ))]
          simp only [eSplit, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          have hprod : ∀ σ₂ : Fin k → SpinConfig N,
              (∏ ℓ : Fin (r + k),
                skGibbsWeight N (singleEdgeCoupling J e x) (Fin.addCases σ₁ σ₂ ℓ)) =
              (∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e x) (σ₁ ℓ)) *
                (∏ ℓ : Fin k, skGibbsWeight N (singleEdgeCoupling J e x) (σ₂ ℓ)) := fun σ₂ ↦ by
            rw [Fin.prod_univ_add]
            simp [Fin.addCases_left, Fin.addCases_right]
          have h1 : ∑ σ₂ : Fin k → SpinConfig N,
              ∏ ℓ : Fin k, skGibbsWeight N (singleEdgeCoupling J e x) (σ₂ ℓ) = 1 := by
            simpa [replicaExpect_def] using replicaExpect_const N k (singleEdgeCoupling J e x) 1
          calc ∑ σ₂ : Fin k → SpinConfig N,
                  A (fun ℓ ↦ Fin.addCases σ₁ σ₂ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
                    ∏ ℓ : Fin (r + k),
                      skGibbsWeight N (singleEdgeCoupling J e x) (Fin.addCases σ₁ σ₂ ℓ)
              = ∑ σ₂ : Fin k → SpinConfig N,
                  (A σ₁ * ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e x) (σ₁ ℓ)) *
                    ∏ ℓ : Fin k, skGibbsWeight N (singleEdgeCoupling J e x) (σ₂ ℓ) := by
                refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
                have hAeq :
                    A (fun ℓ ↦ Fin.addCases σ₁ σ₂ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) = A σ₁ := by
                  congr 1; funext ℓ; exact Fin.addCases_left ℓ
                rw [hAeq, hprod σ₂, ← mul_assoc]
            _ = A σ₁ * ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e x) (σ₁ ℓ) := by
                rw [← Finset.mul_sum, h1, mul_one]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)

/-- Gibbs density ratio comparison (`\label{eq:relative-derivative}` part 2):
for $A \ge 0$, $g_e(x) \le e^{2 r a |x - y|} g_e(y)$. -/
theorem singleEdgeExpect_le_exp_mul {N r : ℕ} (J : Coupling N) (e : Edge N)
    {A : (Fin r → SpinConfig N) → ℝ} (hA : ∀ σ, 0 ≤ A σ) (x y : ℝ) :
    singleEdgeExpect N r J e A x ≤
      Real.exp (2 * (r : ℝ) * (Real.sqrt N)⁻¹ * |x - y|) * singleEdgeExpect N r J e A y := by
  have hdiff : ∀ τ : SpinConfig N,
      |skHamiltonian N (singleEdgeCoupling J e x) τ -
        skHamiltonian N (singleEdgeCoupling J e y) τ| ≤ (Real.sqrt N)⁻¹ * |x - y| := fun τ ↦ by
    rw [skHamiltonian_def, skHamiltonian_def, ← mul_sub,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
    have hrest :
        (∑ e' ∈ Finset.univ.erase e,
          singleEdgeCoupling J e x e' * isingSpin (τ e'.1.1) * isingSpin (τ e'.1.2)) =
        (∑ e' ∈ Finset.univ.erase e,
          singleEdgeCoupling J e y e' * isingSpin (τ e'.1.1) * isingSpin (τ e'.1.2)) :=
      Finset.sum_congr rfl fun e' he' ↦ by
        simp [singleEdgeCoupling_def, Function.update_of_ne (Finset.ne_of_mem_erase he')]
    rw [hrest, add_sub_add_right_eq_sub]
    simp only [singleEdgeCoupling_def, Function.update_self]
    have hfac :
        (Real.sqrt N)⁻¹ *
          (x * isingSpin (τ e.1.1) * isingSpin (τ e.1.2) -
            y * isingSpin (τ e.1.1) * isingSpin (τ e.1.2)) =
        (Real.sqrt N)⁻¹ * (x - y) * edgeSpinProd e τ := by
      rw [edgeSpinProd_def]
      ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N))]
    calc (Real.sqrt N)⁻¹ * |x - y| * |edgeSpinProd e τ|
        ≤ (Real.sqrt N)⁻¹ * |x - y| * 1 :=
          mul_le_mul_of_nonneg_left (abs_edgeSpinProd_le_one e τ) (by positivity)
      _ = (Real.sqrt N)⁻¹ * |x - y| := mul_one _
  have hnum : ∀ τ : SpinConfig N,
      Real.exp (skHamiltonian N (singleEdgeCoupling J e x) τ) ≤
        Real.exp ((Real.sqrt N)⁻¹ * |x - y|) *
          Real.exp (skHamiltonian N (singleEdgeCoupling J e y) τ) := fun τ ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [(abs_le.mp (hdiff τ)).2]
  have hden : skPartition N (singleEdgeCoupling J e y) ≤
      Real.exp ((Real.sqrt N)⁻¹ * |x - y|) * skPartition N (singleEdgeCoupling J e x) := by
    rw [skPartition_def, skPartition_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hdiff τ)).1
    linarith
  have hw : ∀ τ : SpinConfig N,
      skGibbsWeight N (singleEdgeCoupling J e x) τ ≤
        Real.exp (2 * (Real.sqrt N)⁻¹ * |x - y|) *
          skGibbsWeight N (singleEdgeCoupling J e y) τ := fun τ ↦ by
    rw [skGibbsWeight_def, skGibbsWeight_def]
    have hZx : 0 < skPartition N (singleEdgeCoupling J e x) := skPartition_pos N _
    have hZy : 0 < skPartition N (singleEdgeCoupling J e y) := skPartition_pos N _
    have hinv : (skPartition N (singleEdgeCoupling J e x))⁻¹ ≤
        Real.exp ((Real.sqrt N)⁻¹ * |x - y|) *
          (skPartition N (singleEdgeCoupling J e y))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hZy, inv_mul_eq_div, div_le_iff₀ hZx]
      linarith
    have hexp : Real.exp (2 * (Real.sqrt N)⁻¹ * |x - y|) =
        Real.exp ((Real.sqrt N)⁻¹ * |x - y|) * Real.exp ((Real.sqrt N)⁻¹ * |x - y|) := by
      rw [← Real.exp_add]
      ring_nf
    calc Real.exp (skHamiltonian N (singleEdgeCoupling J e x) τ) /
            skPartition N (singleEdgeCoupling J e x)
        = Real.exp (skHamiltonian N (singleEdgeCoupling J e x) τ) *
            (skPartition N (singleEdgeCoupling J e x))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.exp ((Real.sqrt N)⁻¹ * |x - y|) *
              Real.exp (skHamiltonian N (singleEdgeCoupling J e y) τ)) *
            (Real.exp ((Real.sqrt N)⁻¹ * |x - y|) *
              (skPartition N (singleEdgeCoupling J e y))⁻¹) :=
          mul_le_mul (hnum τ) hinv (inv_nonneg.mpr hZx.le) (by positivity)
      _ = Real.exp (2 * (Real.sqrt N)⁻¹ * |x - y|) *
            (Real.exp (skHamiltonian N (singleEdgeCoupling J e y) τ) /
              skPartition N (singleEdgeCoupling J e y)) := by
          rw [hexp, div_eq_mul_inv]
          ring
  rw [singleEdgeExpect_def, singleEdgeExpect_def, replicaExpect_def, replicaExpect_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have hprod : (∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e x) (σ ℓ)) ≤
      Real.exp (2 * (r : ℝ) * (Real.sqrt N)⁻¹ * |x - y|) *
        ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ) := by
    calc (∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e x) (σ ℓ))
        ≤ ∏ ℓ : Fin r, (Real.exp (2 * (Real.sqrt N)⁻¹ * |x - y|) *
            skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ)) := by
          gcongr with ℓ _
          · intro ℓ _
            exact (skGibbsWeight_pos _ _ _).le
          · exact hw _
      _ = Real.exp (2 * (Real.sqrt N)⁻¹ * |x - y|) ^ r *
            ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp (2 * (r : ℝ) * (Real.sqrt N)⁻¹ * |x - y|) *
            ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  calc A σ * ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e x) (σ ℓ)
      ≤ A σ * (Real.exp (2 * (r : ℝ) * (Real.sqrt N)⁻¹ * |x - y|) *
          ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ)) :=
        mul_le_mul_of_nonneg_left hprod (hA σ)
    _ = Real.exp (2 * (r : ℝ) * (Real.sqrt N)⁻¹ * |x - y|) *
          (A σ * ∏ ℓ : Fin r, skGibbsWeight N (singleEdgeCoupling J e y) (σ ℓ)) := by ring

/-- Taylor remainder bound at $0$ for smooth functions `f : ℝ → ℝ`. -/
theorem exists_taylor_zero_remainder_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (n : ℕ) (x : ℝ) :
    ∃ x' ∈ Set.uIcc (0 : ℝ) x,
      |f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 * x ^ k / (Nat.factorial k : ℝ)| ≤
        |iteratedDeriv (n + 1) f x'| * |x| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, left_mem_uIcc, ?_⟩
    rw [Finset.sum_range_succ']
    simp
  · obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0)
      (Ne.symm hx) (n := n) (hf.of_le le_top).contDiffOn
    refine ⟨x', Ioo_subset_Icc_self hx', ?_⟩
    have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) x) := uniqueDiffOn_uIcc (Ne.symm hx)
    have hpoly : taylorWithinEval f n (Set.uIcc (0 : ℝ) x) 0 x =
        ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 * x ^ k / (Nat.factorial k : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le le_top).contDiffAt left_mem_uIcc,
        sub_zero]
      ring
    rw [← hpoly, hrem, sub_zero, abs_div, abs_mul, abs_pow, Nat.abs_cast]

/-- Standard Gaussian moments for $k \in \{0, 1, 2, 3, 4, 5, 6\}$. -/
theorem integral_pow_gaussianReal_zero_one (k : ℕ) (hk : k ≤ 6) :
    ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 =
      match k with
      | 0 => 1
      | 1 => 0
      | 2 => 1
      | 3 => 0
      | 4 => 3
      | 5 => 0
      | 6 => 15
      | _ => 0 := by
  have hmgf : mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) = fun t : ℝ ↦ Real.exp (t ^ 2 / 2) := by
    ext t
    rw [mgf_fun_id_gaussianReal]
    simp
  have hiter : ∫ x : ℝ, x ^ k ∂gaussianReal 0 1 =
      iteratedDeriv k (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 := by
    rw [← hmgf]
    exact (iteratedDeriv_mgf_zero (X := fun y : ℝ ↦ y) (μ := gaussianReal 0 1) (n := k)
      (by simp)).symm
  rw [hiter]
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_fun_id, Nat.cast_ofNat, deriv_fun_pow,
      Nat.add_one_sub_one, pow_one, deriv_id'', mul_one]
    ring
  have hd2 : deriv (fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 2 + 1) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hstep := (hasDerivAt_id t).mul (((hasDerivAt_pow 2 t).div_const 2).exp)
    refine hstep.deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]
    ring
  have hd3 : deriv (fun t : ℝ ↦ (t ^ 2 + 1) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hstep := ((hasDerivAt_pow 2 t).add_const 1).mul (((hasDerivAt_pow 2 t).div_const 2).exp)
    refine hstep.deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hd4 : deriv (fun t : ℝ ↦ (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 4 + 6 * t ^ 2 + 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hstep := ((hasDerivAt_pow 3 t).add ((hasDerivAt_id t).const_mul 3)).mul
      (((hasDerivAt_pow 2 t).div_const 2).exp)
    refine hstep.deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, id_eq, Pi.add_apply]
    ring
  have hd5 : deriv (fun t : ℝ ↦ (t ^ 4 + 6 * t ^ 2 + 3) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 5 + 10 * t ^ 3 + 15 * t) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hstep := (((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul 6)).add_const 3).mul
      (((hasDerivAt_pow 2 t).div_const 2).exp)
    refine hstep.deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.add_apply]
    ring
  have hd6 : deriv (fun t : ℝ ↦ (t ^ 5 + 10 * t ^ 3 + 15 * t) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ ↦ (t ^ 6 + 15 * t ^ 4 + 45 * t ^ 2 + 15) * Real.exp (t ^ 2 / 2) := by
    ext t
    have hstep := (((hasDerivAt_pow 5 t).add ((hasDerivAt_pow 3 t).const_mul 10)).add
      ((hasDerivAt_id t).const_mul 15)).mul (((hasDerivAt_pow 2 t).div_const 2).exp)
    refine hstep.deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, id_eq, Pi.add_apply]
    ring
  interval_cases k
  · simp
  · rw [iteratedDeriv_one, hd1]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd1, hd2, hd3, hd4]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, hd1, hd2, hd3, hd4, hd5]; simp
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3, hd4, hd5, hd6]; simp

end Papers.arxiv_2609_14273
