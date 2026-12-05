module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "A short proof of a
   quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
   $\mathbb{C}$: A simple human exposition", arXiv:2606.11090 (v2),
   https://arxiv.org/abs/2606.11090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11090.KernelIncidence

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Symmetric Kernel Incidence System and Multihomogeneous Bézout Count (Section 7)

This module formalizes Section 7 (`\label{sec:symmetric}`) of Karthik Sheshadri, *"A short proof
of a quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
$\mathbb{C}$: A simple human exposition"* (`arXiv:2606.11090v2`):

* `symmetricIncidenceSystem`: the $(N + m)$-equation symmetric incidence system (Equation (12),
  `\label{eq:symincidence}`, `main.tex:816-824`).
* `symmetric_isolatedLift`: every smooth isolated solution $a \in S$ of system (3) lifts to a
  distinct isolated solution $(a, u_a)$ of system (12) (`main.tex:828`).
* `multihomogBezoutBound_symmetricIncidence_eq` and `symmetric_detCount`: exact evaluation of the
  `2`-group multihomogeneous Bézout bound $[X^N U^m] X U (X + U)^m (2 U)^{N - 2} =
  2^{N - 2} \binom{m}{N - 1}$ and the resulting bound $|S| \le 2^{N - 2} \binom{m}{N - 1}$
  (`main.tex:835-838`).
-/

public section

namespace Papers.arxiv_2606_11090

open Matrix MvPolynomial PaperLib PaperLib.AlgebraicGeometry
open scoped Topology

/-- The `2`-group variable index type `(x, u) ∈ ℂ^N × ℂ^m` for the symmetric incidence system
(Equation (12), `main.tex:815-825`). -/
abbrev SymmetricIncidenceVar (N m : ℕ) : Type :=
  Σ l : Fin 2, Fin (![N, m] l)

/-- Packs `(x, u) ∈ ℂ^N × ℂ^m` into `SymmetricIncidenceVar N m → ℂ`. -/
def mkSymmetricPair {N m : ℕ} (x : Fin N → ℂ) (u : Fin m → ℂ) :
    SymmetricIncidenceVar N m → ℂ
  | ⟨0, i⟩ => x i
  | ⟨1, j⟩ => u j

/-- Extracts $x \in \mathbb{C}^N$ from `SymmetricIncidenceVar N m → ℂ`. -/
def symmX {N m : ℕ} (z : SymmetricIncidenceVar N m → ℂ) : Fin N → ℂ := fun i ↦ z ⟨0, i⟩

private def symmU {N m : ℕ} (z : SymmetricIncidenceVar N m → ℂ) : Fin m → ℂ := fun j ↦ z ⟨1, j⟩

private lemma mkSymmetricPair_eta {N m : ℕ} (z : SymmetricIncidenceVar N m → ℂ) :
    mkSymmetricPair (symmX z) (symmU z) = z := by
  ext ⟨l, idx⟩
  fin_cases l <;> rfl

/-- The $(N + m)$-equation index type for the symmetric incidence system (Equation (12),
`main.tex:816-825`). -/
abbrev SymmetricIncidenceEqn (N m : ℕ) : Type :=
  Option (Option (Fin m ⊕ Fin (N - 2)))

private noncomputable def symmPencilEntry {N m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℂ)
    (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (r c : Fin m) :
    MvPolynomial (SymmetricIncidenceVar N m) ℂ :=
  C (A₀ r c) + ∑ i : Fin N, C (A i r c) * X ⟨0, i⟩

/-- The $(N + m)$-equation symmetric incidence polynomial system (Equation (12),
`\label{eq:symincidence}`, `main.tex:816-824`). -/
noncomputable def symmetricIncidenceSystem {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (q : Fin m → ℂ) :
    SymmetricIncidenceEqn N m → MvPolynomial (SymmetricIncidenceVar N m) ℂ
  | none => X ⟨0, ⟨N - 2, by dsimp; omega⟩⟩ - 1
  | some none => (∑ j : Fin m, C (q j) * X ⟨1, j⟩) - 1
  | some (some (Sum.inl r)) =>
      ∑ c : Fin m, symmPencilEntry A₀ A r c * X ⟨1, c⟩
  | some (some (Sum.inr i)) =>
      let B := A ⟨i.1, by have := i.2; omega⟩ - α • A ⟨N - 2, by omega⟩
      ∑ r : Fin m, ∑ c : Fin m, C (B r c) * (X ⟨1, r⟩ * X ⟨1, c⟩)

/-- Multidegree matrix for `symmetricIncidenceSystem` (`main.tex:830-833`). -/
def symmetricIncidenceDeg (N m : ℕ) : SymmetricIncidenceEqn N m → Fin 2 → ℕ
  | none => Pi.single 0 1
  | some none => Pi.single 1 1
  | some (some (Sum.inl _)) => ![1, 1]
  | some (some (Sum.inr _)) => ![0, 2]

private lemma isMultidegreeBounded_symmetricIncidenceSystem {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (q : Fin m → ℂ) (eq : SymmetricIncidenceEqn N m) :
    IsMultidegreeBounded (r := ![N, m]) (symmetricIncidenceDeg N m eq)
      (symmetricIncidenceSystem hN A₀ A α q eq) := by
  have hpen : ∀ r c : Fin m,
      IsMultidegreeBounded (r := ![N, m]) (Pi.single (0 : Fin 2) 1)
        (symmPencilEntry A₀ A r c) := fun r c ↦ by
    refine (isMultidegreeBounded_C (r := ![N, m]) _ _).add
      (IsMultidegreeBounded.sum (r := ![N, m]) _ _ fun i _ ↦ ?_)
    exact (isMultidegreeBounded_X (r := ![N, m]) (0 : Fin 2) i).C_mul _
  rcases eq with (_ | _ | (r | i))
  · exact (isMultidegreeBounded_X (r := ![N, m]) (0 : Fin 2) ⟨N - 2, by dsimp; omega⟩).sub
      (isMultidegreeBounded_one (r := ![N, m]) _)
  · refine (IsMultidegreeBounded.sum (r := ![N, m]) _ _ fun j _ ↦ ?_).sub
      (isMultidegreeBounded_one (r := ![N, m]) _)
    exact (isMultidegreeBounded_X (r := ![N, m]) (1 : Fin 2) j).C_mul _
  · refine IsMultidegreeBounded.sum (r := ![N, m]) _ _ fun c _ ↦ ?_
    refine ((hpen r c).mul (isMultidegreeBounded_X (r := ![N, m]) (1 : Fin 2) c)).mono fun l ↦ ?_
    fin_cases l <;> simp [symmetricIncidenceDeg]
  · refine IsMultidegreeBounded.sum (r := ![N, m]) _ _ fun r _ ↦
      IsMultidegreeBounded.sum (r := ![N, m]) _ _ fun c _ ↦ ?_
    refine (((isMultidegreeBounded_X (r := ![N, m]) (1 : Fin 2) r).mul
      (isMultidegreeBounded_X (r := ![N, m]) (1 : Fin 2) c)).C_mul _).mono fun l ↦ ?_
    fin_cases l <;> simp [symmetricIncidenceDeg]

private lemma eval_symmetricIncidenceSystem_eq_zero_iff {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ) (α : ℂ)
    (q : Fin m → ℂ) (z : SymmetricIncidenceVar N m → ℂ) :
    (∀ eq : SymmetricIncidenceEqn N m,
        eval z (symmetricIncidenceSystem hN A₀ A α q eq) = 0) ↔
      symmX z ⟨N - 2, by omega⟩ = 1 ∧
        q ⬝ᵥ symmU z = 1 ∧
        affinePencilEval A₀ A (symmX z) *ᵥ symmU z = 0 ∧
        ∀ i : Fin (N - 2),
          symmU z ⬝ᵥ
            ((A ⟨i.1, by have := i.2; omega⟩ - α • A ⟨N - 2, by omega⟩) *ᵥ symmU z) = 0 := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, fun i ↦ ?_⟩
    · simpa [symmetricIncidenceSystem, symmX, sub_eq_zero] using hall none
    · simpa [symmetricIncidenceSystem, symmU, dotProduct, sub_eq_zero] using hall (some none)
    · ext r
      have hr := hall (some (some (Sum.inl r)))
      simpa [symmetricIncidenceSystem, symmPencilEntry, affinePencilEval_apply, mulVec, dotProduct,
        symmX, symmU, mul_comm] using hr
    · have hi := hall (some (some (Sum.inr i)))
      simp only [symmetricIncidenceSystem, map_sum, eval_mul, eval_C, eval_X, dotProduct, mulVec,
        Finset.mul_sum] at hi ⊢
      rw [← hi]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        dsimp [symmU]
        ring
  · rintro ⟨hx1, hqu, hker, hB⟩ eq
    rcases eq with (_ | _ | (r | i))
    · simpa [symmetricIncidenceSystem, symmX, sub_eq_zero] using hx1
    · simpa [symmetricIncidenceSystem, symmU, dotProduct, sub_eq_zero] using hqu
    · have hr := congrFun hker r
      simpa [symmetricIncidenceSystem, symmPencilEntry, affinePencilEval_apply, mulVec, dotProduct,
        symmX, symmU, mul_comm] using hr
    · have hi := hB i
      simp only [symmetricIncidenceSystem, map_sum, eval_mul, eval_C, eval_X]
      simp only [dotProduct, mulVec, Finset.mul_sum] at hi
      rw [← hi]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        dsimp [symmU]
        ring

/-- **Symmetric isolated lift (Section 7, `main.tex:828`)**: for a transpose-symmetric matrix
pencil $A(X)$, every smooth isolated solution $a \in S$ of system (3) lifts to a distinct isolated
solution $(a, u_a)$ of the $(N + m)$-equation symmetric incidence system (12). -/
theorem symmetric_isolatedLift {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ)
    (hA₀ : A₀.IsSymm) (hA : ∀ i : Fin N, (A i).IsSymm) (α : ℂ)
    (S : Finset (Fin N → ℂ))
    (hS_iso : ∀ a ∈ S, IsIsolatedZero (sliceSystemPoly (affinePencil A₀ A).det α) a)
    (hS_smooth : ∀ a ∈ S, IsSmoothZero (affinePencil A₀ A).det a) :
    ∃ (q : Fin m → ℂ) (lift : (Fin N → ℂ) → SymmetricIncidenceVar N m → ℂ),
      (∀ a ∈ S, symmX (lift a) = a) ∧
      Set.InjOn lift (↑S : Set (Fin N → ℂ)) ∧
      ∀ a ∈ S, IsIsolatedZero (symmetricIncidenceSystem hN A₀ A α q) (lift a) := by
  classical
  have hcorank : ∀ a ∈ S,
      ∃ (u₀ : Fin m → ℂ) (c₀ : ℂ),
        u₀ ≠ 0 ∧ c₀ ≠ 0 ∧
          affinePencilEval A₀ A a *ᵥ u₀ = 0 ∧
          (affinePencilEval A₀ A a).adjugate = c₀ • Matrix.vecMulVec u₀ u₀ := fun a ha ↦
    isSymm_exists_adjugate_eq_smul_vecMulVec_self (IsSymm.affinePencilEval hA₀ hA a)
      (rank_affinePencilEval_of_isSmoothZero A₀ A (hS_smooth a ha))
  choose u₀ c₀ hu₀ hc₀ hu_ker hadj using fun (a : S) ↦ hcorank a.1 a.2
  obtain ⟨q, hq_all⟩ := exists_forall_dotProduct_ne_zero (Finset.univ : Finset S) u₀ fun a _ ↦
    hu₀ a
  let lift : (Fin N → ℂ) → SymmetricIncidenceVar N m → ℂ := fun a ↦
    if ha : a ∈ S then
      mkSymmetricPair a ((q ⬝ᵥ u₀ ⟨a, ha⟩)⁻¹ • u₀ ⟨a, ha⟩)
    else mkSymmetricPair a 0
  have hproj : ∀ a ∈ S, symmX (lift a) = a := fun a ha ↦ by
    ext i
    simp [lift, ha, symmX, mkSymmetricPair]
  have hinj : Set.InjOn lift (↑S : Set (Fin N → ℂ)) := fun a₁ ha₁ a₂ ha₂ heq ↦ by
    rw [← hproj a₁ ha₁, ← hproj a₂ ha₂, heq]
  refine ⟨q, lift, hproj, hinj, fun a ha ↦ ?_⟩
  let aS : S := ⟨a, ha⟩
  have hqu_ne : q ⬝ᵥ u₀ aS ≠ 0 := by
    rw [dotProduct_comm]
    exact hq_all aS (Finset.mem_univ _)
  let ua : Fin m → ℂ := (q ⬝ᵥ u₀ aS)⁻¹ • u₀ aS
  have hlift_eq : lift a = mkSymmetricPair a ua := by simp [lift, ha, ua, aS]
  rw [hlift_eq]
  have hua_ne : ua ≠ 0 := smul_ne_zero (inv_ne_zero hqu_ne) (hu₀ aS)
  have hua_ker : affinePencilEval A₀ A a *ᵥ ua = 0 := by
    dsimp only [ua]
    rw [mulVec_smul, hu_ker aS, smul_zero]
  have hua_tr_ker : (affinePencilEval A₀ A a)ᵀ *ᵥ ua = 0 := by
    rwa [(IsSymm.affinePencilEval hA₀ hA a).eq]
  have hua_norm : q ⬝ᵥ ua = 1 := by
    simp [ua, dotProduct_smul, inv_mul_cancel₀ hqu_ne]
  have hiso_a := hS_iso a ha
  have hslice_a : sliceSystemMap (affinePencil A₀ A).det α a = 0 := by
    ext r
    rw [sliceSystemMap_apply, Pi.zero_apply]
    exact hiso_a.eval_eq_zero r
  rw [sliceSystemMap_eq_zero_iff hN] at hslice_a
  rcases hslice_a with ⟨_, ha_penult, ha_deriv⟩
  have hrank_a := rank_affinePencilEval_of_isSmoothZero A₀ A (hS_smooth a ha)
  obtain ⟨lam_a, hlam_a_ne, _, hjac_a⟩ :=
    lemma_4_1_adjugate A₀ A hrank_a hua_ne hua_ne hua_tr_ker hua_ker
  have hz_zero :
      ∀ eq : SymmetricIncidenceEqn N m,
        eval (mkSymmetricPair a ua) (symmetricIncidenceSystem hN A₀ A α q eq) = 0 := by
    rw [eval_symmetricIncidenceSystem_eq_zero_iff]
    refine ⟨ha_penult, hua_norm, hua_ker, fun i ↦ ?_⟩
    have hPi := ha_deriv i
    rw [eval_derivDiffPoly, hjac_a ⟨i.1, by have := i.2; omega⟩,
      hjac_a ⟨N - 2, by omega⟩] at hPi
    have hmul :
        lam_a * (ua ⬝ᵥ ((A ⟨i.1, by have := i.2; omega⟩ - α • A ⟨N - 2, by omega⟩) *ᵥ ua)) =
          0 := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      linear_combination hPi
    exact (mul_eq_zero.mp hmul).resolve_left hlam_a_ne
  have hadj_a_ne : (affinePencilEval A₀ A a).adjugate ≠ 0 := by
    rw [hadj aS]
    intro h0
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (hu₀ aS)
    have hrr : c₀ aS * (u₀ aS r₀ * u₀ aS r₀) = 0 := by
      simpa [vecMulVec_apply] using congr($h0 r₀ r₀)
    rcases mul_eq_zero.mp hrr with h1 | h2
    · exact hc₀ aS h1
    · rcases mul_eq_zero.mp h2 with h3 | h3 <;> exact hr₀ (by simp [h3])
  obtain ⟨r₀, hr₀_row⟩ := Function.ne_iff.mp hadj_a_ne
  obtain ⟨k₀, hrk₀_ne⟩ := Function.ne_iff.mp hr₀_row
  have hpoly_adj :
      ∀ x : Fin N → ℂ,
        (affinePencilEval A₀ A x).adjugate r₀ k₀ =
          eval x ((affinePencil A₀ A).adjugate r₀ k₀) := fun x ↦ by
    have hpen : (MvPolynomial.eval x).mapMatrix (affinePencil A₀ A) = affinePencilEval A₀ A x := by
      ext r' c'
      simp [affinePencilEval_apply, affinePencil_apply, mul_comm]
    have hmat := RingHom.map_adjugate (MvPolynomial.eval x) (affinePencil A₀ A)
    rw [hpen] at hmat
    exact (congr($hmat r₀ k₀)).symm
  have hcont_minor :
      Continuous (fun x : Fin N → ℂ ↦ (affinePencilEval A₀ A x).adjugate r₀ k₀) := by
    simp_rw [hpoly_adj]
    exact continuous_eval_mvPolynomial _
  have hV₁ : ∀ᶠ x in 𝓝 a, (affinePencilEval A₀ A x).adjugate r₀ k₀ ≠ 0 :=
    hcont_minor.continuousAt.eventually_ne hrk₀_ne
  rcases isIsolatedZero_iff.mp hiso_a with ⟨_, V₂, hV₂, hiso_V₂⟩
  have hcont_symmX : Continuous (symmX (N := N) (m := m)) :=
    continuous_pi fun i ↦ continuous_apply (⟨0, i⟩ : SymmetricIncidenceVar N m)
  have hsymm_mk : symmX (mkSymmetricPair a ua) = a := by
    ext i
    rfl
  let U : Set (SymmetricIncidenceVar N m → ℂ) :=
    symmX ⁻¹' ({x | (affinePencilEval A₀ A x).adjugate r₀ k₀ ≠ 0} ∩ V₂)
  have hU_mem : U ∈ 𝓝 (mkSymmetricPair a ua) := by
    refine hcont_symmX.continuousAt.preimage_mem_nhds ?_
    rw [hsymm_mk]
    exact Filter.inter_mem hV₁ hV₂
  rw [isIsolatedZero_iff]
  refine ⟨hz_zero, U, hU_mem, fun z hzU hz_sol ↦ ?_⟩
  rcases hzU with ⟨hadj_z_rk, hx_V₂⟩
  rw [eval_symmetricIncidenceSystem_eq_zero_iff] at hz_sol
  rcases hz_sol with ⟨hx1, hqu, hker_z, hB⟩
  let x := symmX z
  let u := symmU z
  have hu_ne : u ≠ 0 := by
    intro hu0
    dsimp [u] at hu0
    simp [hu0] at hqu
  have hdet_x : (affinePencilEval A₀ A x).det = 0 := by
    by_contra hdet_ne
    have hunit : IsUnit (affinePencilEval A₀ A x) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)
    exact hu_ne ((Matrix.mulVec_injective_iff_isUnit.mpr hunit) (by simpa [x, u] using hker_z))
  have hadj_x_ne : (affinePencilEval A₀ A x).adjugate ≠ 0 := fun h0 ↦
    hadj_z_rk (congr($h0 r₀ k₀))
  have hrank_x : (affinePencilEval A₀ A x).rank + 1 = m :=
    rank_add_one_eq_of_det_eq_zero_and_adjugate_ne_zero hdet_x hadj_x_ne
  have hu_tr_ker_x : (affinePencilEval A₀ A x)ᵀ *ᵥ u = 0 := by
    rwa [(IsSymm.affinePencilEval hA₀ hA x).eq]
  obtain ⟨lam_x, _, _, hjac_x⟩ :=
    lemma_4_1_adjugate A₀ A hrank_x hu_ne hu_ne hu_tr_ker_x hker_z
  have hslice_x : ∀ r : Fin N,
      eval x (sliceSystemPoly (affinePencil A₀ A).det α r) = 0 := by
    have hmap : sliceSystemMap (affinePencil A₀ A).det α x = 0 := by
      rw [sliceSystemMap_eq_zero_iff hN]
      refine ⟨by simpa using hdet_x, hx1, fun i ↦ ?_⟩
      rw [eval_derivDiffPoly, hjac_x ⟨i.1, by have := i.2; omega⟩, hjac_x ⟨N - 2, by omega⟩]
      have hBi := hB i
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hBi
      linear_combination lam_x * hBi
    exact fun r ↦ by rw [← sliceSystemMap_apply, hmap]; rfl
  have hxa : x = a := hiso_V₂ x hx_V₂ hslice_x
  have hua_eq : u = ua := by
    have hker_a : affinePencilEval A₀ A a *ᵥ u = 0 := by
      have hxa' : symmX z = a := hxa
      rwa [← hxa']
    obtain ⟨c, hu_span⟩ :=
      exists_eq_smul_of_mulVec_eq_zero_of_rank_add_one_eq hrank_a (hu₀ aS) (hu_ker aS) hker_a
    have hscalar : c = (q ⬝ᵥ u₀ aS)⁻¹ := by
      have h1 : c * (q ⬝ᵥ u₀ aS) = 1 := by
        change q ⬝ᵥ u = 1 at hqu
        rwa [hu_span, dotProduct_smul, smul_eq_mul] at hqu
      exact eq_inv_of_mul_eq_one_left h1
    rw [hu_span, hscalar]
  rw [← mkSymmetricPair_eta z]
  dsimp [x, u] at hxa hua_eq
  rw [hxa, hua_eq]

/-- **Section 7 symmetric Bézout evaluation (`main.tex:835-838`)**: for $N \ge 2$ and $m \ge 1$,
$[X^N U^m] X U (X + U)^m (2 U)^{N - 2} = 2^{N - 2} \binom{m}{N - 1}$. -/
theorem multihomogBezoutBound_symmetricIncidence_eq {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    multihomogBezoutBound ![N, m] (symmetricIncidenceDeg N m) =
      2 ^ (N - 2) * m.choose (N - 1) := by
  classical
  let d1 : Option (Fin m ⊕ Fin (N - 2)) → Fin 2 → ℕ :=
    fun eq ↦ symmetricIncidenceDeg N m (some eq)
  let d0 : (Fin m ⊕ Fin (N - 2)) → Fin 2 → ℕ :=
    fun eq ↦ d1 (some eq)
  have hd1_eq : symmetricIncidenceDeg N m = fun x ↦ Option.elim x (Pi.single 0 1) d1 := by
    ext x l
    cases x <;> rfl
  have hpeel0 :
      multihomogBezoutBound ![N, m] (symmetricIncidenceDeg N m) =
        multihomogBezoutBound (Function.update (![N, m] : Fin 2 → ℕ) 0 (N - 1)) d1 := by
    rw [hd1_eq]
    exact multihomogBezoutBound_option_single (![N, m] : Fin 2 → ℕ) 0 (by dsimp; omega) d1
  have hupd0 : Function.update (![N, m] : Fin 2 → ℕ) 0 (N - 1) = ![N - 1, m] := by
    ext l
    fin_cases l <;> rfl
  rw [hpeel0, hupd0]
  have hd0_eq : d1 = fun x ↦ Option.elim x (Pi.single 1 1) d0 := by
    ext x l
    cases x <;> rfl
  have hpeel1 :
      multihomogBezoutBound ![N - 1, m] d1 =
        multihomogBezoutBound (Function.update (![N - 1, m] : Fin 2 → ℕ) 1 (m - 1)) d0 := by
    rw [hd0_eq]
    exact multihomogBezoutBound_option_single (![N - 1, m] : Fin 2 → ℕ) 1 (by dsimp; omega) d0
  have hupd1 : Function.update (![N - 1, m] : Fin 2 → ℕ) 1 (m - 1) = ![N - 1, m - 1] := by
    ext l
    fin_cases l <;> rfl
  rw [hpeel1, hupd1, multihomogBezoutBound_eq_coeff_chowPoly, multihomogChowPoly_sum]
  have hf1 :
      multihomogChowPoly (fun r : Fin m ↦ d0 (Sum.inl r)) =
        (X 0 + X 1 : MvPolynomial (Fin 2) ℕ) ^ m := by
    have hd_eq : (fun r : Fin m ↦ d0 (Sum.inl r)) = fun _ ↦ ![1, 1] := rfl
    rw [hd_eq, multihomogChowPoly_fin]
    simp [Fin.sum_univ_two]
  have hf2 :
      multihomogChowPoly (fun i : Fin (N - 2) ↦ d0 (Sum.inr i)) =
        MvPolynomial.monomial (Finsupp.single 1 (N - 2)) (2 ^ (N - 2)) := by
    have hd_eq : (fun i : Fin (N - 2) ↦ d0 (Sum.inr i)) = fun _ ↦ ![0, 2] := rfl
    rw [hd_eq, multihomogChowPoly_fin]
    have hlin :
        (∑ l : Fin 2, C ((![0, 2] : Fin 2 → ℕ) l) * X l : MvPolynomial (Fin 2) ℕ) =
          C 2 * X 1 := by
      simp [Fin.sum_univ_two]
    rw [hlin, mul_pow, ← map_pow C, X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hf1, hf2, coeff_mul_monomial']
  let t : Fin 2 →₀ ℕ := multihomogTargetExp ![N - 1, m - 1]
  change (if Finsupp.single (1 : Fin 2) (N - 2) ≤ t then
      ((X 0 + X 1 : MvPolynomial (Fin 2) ℕ) ^ m).coeff (t - Finsupp.single 1 (N - 2)) *
        2 ^ (N - 2)
    else 0) = 2 ^ (N - 2) * m.choose (N - 1)
  by_cases hle : N - 1 ≤ m
  · have hsingle_le : Finsupp.single (1 : Fin 2) (N - 2) ≤ t := by
      intro l
      fin_cases l <;> simp [t]
      omega
    rw [ite_eq_left hsingle_le, coeff_X_add_X_pow (by decide : (0 : Fin 2) ≠ 1)]
    let s : Fin 2 →₀ ℕ := t - Finsupp.single 1 (N - 2)
    have hs0 : s 0 = N - 1 := by simp [s, t]
    have hs1 : s 1 = m - (N - 1) := by
      simp only [s, t, Finsupp.tsub_apply, multihomogTargetExp_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Finsupp.single_eq_same]
      omega
    have hcond :
        s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) ∧ s 0 + s 1 = m := by
      refine ⟨Finsupp.ext fun l ↦ by fin_cases l <;> simp [s, t], ?_⟩
      omega
    change (if s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) ∧ s 0 + s 1 = m then
        m.choose (s 0) else 0) * 2 ^ (N - 2) = 2 ^ (N - 2) * m.choose (N - 1)
    rw [ite_eq_left hcond, hs0, mul_comm]
  · have hlt : m < N - 1 := Nat.lt_of_not_ge hle
    rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    split_ifs with hsingle_le
    · rw [coeff_X_add_X_pow (by decide : (0 : Fin 2) ≠ 1)]
      let s : Fin 2 →₀ ℕ := t - Finsupp.single 1 (N - 2)
      have hs0 : s 0 = N - 1 := by simp [s, t]
      change (if s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) ∧ s 0 + s 1 = m then
          m.choose (s 0) else 0) * 2 ^ (N - 2) = 0
      have hnot : ¬ (s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) ∧ s 0 + s 1 = m) := by
        intro hcond
        omega
      rw [ite_eq_right hnot, zero_mul]
    · rfl

/-- **Section 7 symmetric determinant count (`main.tex:835-838`)**: for a transpose-symmetric
$m \times m$ affine-linear matrix pencil $A(X)$ (`2 ≤ N`), any finite set `S` of smooth isolated
solutions of system (3) satisfies $|S| \le 2^{N - 2} \binom{m}{N - 1}$. -/
theorem symmetric_detCount {N m : ℕ} (hN : 2 ≤ N)
    (A₀ : Matrix (Fin m) (Fin m) ℂ) (A : Fin N → Matrix (Fin m) (Fin m) ℂ)
    (hA₀ : A₀.IsSymm) (hA : ∀ i : Fin N, (A i).IsSymm) (α : ℂ)
    (S : Finset (Fin N → ℂ))
    (hS_iso : ∀ a ∈ S, IsIsolatedZero (sliceSystemPoly (affinePencil A₀ A).det α) a)
    (hS_smooth : ∀ a ∈ S, IsSmoothZero (affinePencil A₀ A).det a) :
    S.card ≤ 2 ^ (N - 2) * m.choose (N - 1) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hf1 : eval a (affinePencil A₀ A).det = 1 := by simp [Matrix.det_isEmpty]
      have hf0 := (hS_smooth a ha).1
      rw [hf1] at hf0
      exact one_ne_zero hf0
    simp [hS_empty]
  · have hm : 1 ≤ m := by omega
    obtain ⟨q, lift, _, hinj, hlift_iso⟩ :=
      symmetric_isolatedLift hN A₀ A hA₀ hA α S hS_iso hS_smooth
    have hcard_eq :
        Fintype.card (SymmetricIncidenceEqn N m) = ∑ l : Fin 2, (![N, m] : Fin 2 → ℕ) l := by
      simp [SymmetricIncidenceEqn, Fin.sum_univ_two]
      omega
    have hbez :=
      theorem_5_1_multihomogeneousBezout ![N, m]
        (symmetricIncidenceSystem hN A₀ A α q) (symmetricIncidenceDeg N m) hcard_eq
        (isMultidegreeBounded_symmetricIncidenceSystem hN A₀ A α q)
        (S.image lift) (fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          exact hlift_iso a ha)
    rw [Finset.card_image_of_injOn hinj,
      multihomogBezoutBound_symmetricIncidence_eq hN hm] at hbez
    exact hbez

end Papers.arxiv_2606_11090
