module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Papers.arxiv_2610_05820.ConservativeAndStableFluxes
public import Papers.arxiv_2610_05820.Defs
public import Papers.arxiv_2610_05820.EntropyAnalysis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# General Curvilinear DGSEM Operators, Entropy Rate, and Well-Balancedness

High-order curvilinear DGSEM fluctuation operators, elementwise and multi-element entropy rate
identities, time-derivative entropy rates for 2D vector-invariant Euler, hydrostatic
well-balancedness reduction, and upper-triangular nonconservative reduction
(`arXiv:2610.05820`, `2_vector_invariant_form.tex`, Section 7, L684–892), under standard
Lean axioms.

## Formalization Notes
None.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2610_05820
open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin (gllRefWeights gllRefWeights_pos)

/-! ### 1. 2D Curvilinear Face Indexing and Outward Contravariant Normals -/

/-- Maps axis `α`, `side` (`0` for `-1`, `1` for `+1`), and tangential node `j` to `[-1, 1]^2`. -/
def faceNode2D (P : ℕ) (α side : Fin 2) (j : Fin (P + 1)) : Fin 2 → Fin (P + 1) :=
  fun β ↦ if β = α then (if side = 0 then 0 else Fin.last P) else j
theorem faceNode2D_def (P : ℕ) (α side : Fin 2) (j : Fin (P + 1)) : faceNode2D P α side j =
    fun β ↦ if β = α then (if side = 0 then 0 else Fin.last P) else j := by rfl
@[simp, grind =] theorem faceNode2D_self (P : ℕ) (α side : Fin 2) (j : Fin (P + 1)) :
    faceNode2D P α side j α = if side = 0 then 0 else Fin.last P := by simp [faceNode2D]
@[simp, grind =] theorem faceNode2D_other (P : ℕ) {α β : Fin 2} (hβα : β ≠ α) (side : Fin 2)
    (j : Fin (P + 1)) : faceNode2D P α side j β = j := by simp [faceNode2D, hβα]
theorem faceNode2D_other_axis (P : ℕ) (α side : Fin 2) (j : Fin (P + 1)) :
    (if α = 0 then faceNode2D P 0 side j 1 else faceNode2D P 1 side j 0) = j := by
  fin_cases α <;> simp [faceNode2D]

/-- Outward contravariant normal `(if side = 0 then -1 else 1) * Ja α · idx` along `α`. -/
noncomputable def outwardNormal2D {P : ℕ} (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (α side : Fin 2) (idx : Fin 2 → Fin (P + 1)) (l : Fin 2) : ℝ :=
  (if side = 0 then (-1 : ℝ) else 1) * Ja α l idx
theorem outwardNormal2D_def {P : ℕ} (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (α side : Fin 2) (idx : Fin 2 → Fin (P + 1)) : outwardNormal2D Ja α side idx =
    fun l ↦ (if side = 0 then (-1 : ℝ) else 1) * Ja α l idx := by rfl
@[simp, grind =] theorem outwardNormal2D_apply {P : ℕ}
    (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ) (α side : Fin 2)
    (idx : Fin 2 → Fin (P + 1)) (l : Fin 2) :
    outwardNormal2D Ja α side idx l = (if side = 0 then (-1 : ℝ) else 1) * Ja α l idx := by rfl

private lemma fin_zero_ne_last {P : ℕ} (hP : 1 ≤ P) : (0 : Fin (P + 1)) ≠ Fin.last P := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

private lemma sum_endpoints_add {P : ℕ} (hP : 1 ≤ P) (F : Fin (P + 1) → ℝ)
    (hz : ∀ i : Fin (P + 1), i ≠ 0 → i ≠ Fin.last P → F i = 0) :
    ∑ i : Fin (P + 1), F i = F 0 + F (Fin.last P) :=
  Finset.sum_eq_add (0 : Fin (P + 1)) (Fin.last P) (fin_zero_ne_last hP)
    (fun i _ ⟨h0, hL⟩ ↦ hz i h0 hL) (fun h ↦ absurd (Finset.mem_univ _) h)
    fun h ↦ absurd (Finset.mem_univ _) h

private lemma sbpBoundaryOp_diag_sum {P : ℕ} (hP : 1 ≤ P) (f : Fin (P + 1) → ℝ) :
    ∑ i : Fin (P + 1), sbpBoundaryOp (P + 1) i i * f i = -f 0 + f (Fin.last P) := by
  have hN : 2 ≤ P + 1 := by omega
  have hb0 : sbpBoundaryOp (P + 1) 0 0 = -1 := sbpBoundaryOp_apply_zero_zero hN
  have hbl : sbpBoundaryOp (P + 1) (Fin.last P) (Fin.last P) = 1 :=
    sbpBoundaryOp_apply_last_last hN
  rw [sum_endpoints_add hP (fun i ↦ sbpBoundaryOp (P + 1) i i * f i) fun i hi0 hil ↦ by
      rw [sbpBoundaryOp_apply_interior hN (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h))
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h ↦ hil (Fin.ext h)), zero_mul],
    hb0, hbl]; ring

private lemma fin2_erase_zero : Finset.univ.erase (0 : Fin 2) = {1} := by decide
private lemma fin2_erase_one : Finset.univ.erase (1 : Fin 2) = {0} := by decide
private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
private lemma sum_fin2_pi {N : ℕ} (F : (Fin 2 → Fin N) → ℝ) :
    ∑ idx : Fin 2 → Fin N, F idx = ∑ i : Fin N, ∑ j : Fin N, F ![i, j] :=
  (Fintype.sum_equiv ⟨fun x ↦ (x 0, x 1), fun p ↦ ![p.1, p.2], fun _ ↦ by
      ext α; fin_cases α <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩ F (fun p ↦ F ![p.1, p.2])
    fun _ ↦ by congr 1; ext α; fin_cases α <;> rfl).trans (Fintype.sum_prod_type _)

/-- Reduces the `sbpBoundaryOp` contraction over a 2D tensor-product grid along axis `α` to the
sum over the two opposing faces `side ∈ {0, 1}` and tangential nodes `j : Fin (P + 1)`. -/
theorem sum_sbpBoundary_face2D {P : ℕ} (hP : 1 ≤ P) (ω : Fin (P + 1) → ℝ) (α : Fin 2)
    (G : (Fin 2 → Fin (P + 1)) → ℝ) :
    ∑ idx : Fin 2 → Fin (P + 1),
        (∏ β ∈ Finset.univ.erase α, ω (idx β)) * sbpBoundaryOp (P + 1) (idx α) (idx α) * G idx =
      ∑ side : Fin 2, ∑ j : Fin (P + 1),
        ω j * ((if side = 0 then (-1 : ℝ) else 1) * G (faceNode2D P α side j)) := by
  have hstep (H : Fin (P + 1) → Fin (P + 1) → ℝ) :
      (∑ j : Fin (P + 1), ∑ i : Fin (P + 1), ω j * sbpBoundaryOp (P + 1) i i * H i j) =
        ∑ j : Fin (P + 1), ω j * (-H 0 j + H (Fin.last P) j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← sbpBoundaryOp_diag_sum hP (fun i ↦ H i j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [sum_fin2_pi, Fin.sum_univ_two]; rcases fin_two_cases α with rfl | rfl
  · simp only [fin2_erase_zero, Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero,
      ↓reduceIte, one_ne_zero]
    rw [Finset.sum_comm, hstep (fun i j ↦ G ![i, j]), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show faceNode2D P 0 0 j = ![0, j] from by ext β; fin_cases β <;> rfl,
        show faceNode2D P 0 1 j = ![Fin.last P, j] from by ext β; fin_cases β <;> rfl]; ring
  · simp only [fin2_erase_one, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, one_ne_zero]
    rw [hstep (fun j i ↦ G ![i, j]), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show faceNode2D P 1 0 j = ![j, 0] from by ext β; fin_cases β <;> rfl,
        show faceNode2D P 1 1 j = ![j, Fin.last P] from by ext β; fin_cases β <;> rfl]; ring

/-! ### 2. Curvilinear DGSEM Volume and Surface Semidiscrete Operators -/

section VolOp
variable {P m r : ℕ} (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
  (g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)) (FVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ)
  (HVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
  (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))

/-- Curvilinear high-order DGSEM split-form volume operator `\mathrm{VOL}_i`
(`\eqref{volume_terms_curvilinear}`) on `(P + 1)^2` Gauss–Lobatto–Legendre nodes. -/
noncomputable def dgsemVolTerm (idx : Fin 2 → Fin (P + 1)) : Fin m → ℝ :=
  curvilinearVolTerm (gllDiffMatrix P) Ja g FVol HVol q idx
theorem dgsemVolTerm_def : dgsemVolTerm Ja g FVol HVol q =
    curvilinearVolTerm (gllDiffMatrix P) Ja g FVol HVol q := by rfl
@[simp, grind =] theorem dgsemVolTerm_apply (idx : Fin 2 → Fin (P + 1)) :
    dgsemVolTerm Ja g FVol HVol q idx =
      curvilinearVolTerm (gllDiffMatrix P) Ja g FVol HVol q idx := by rfl
end VolOp

section SurfOps
variable {P m r : ℕ} (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
  (f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)) (g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ))
  (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
  (HSurf : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
  (ω : Fin (P + 1) → ℝ)

/-- Directional curvilinear DGSEM surface operator along reference coordinate axis `α : Fin 2`
(`\eqref{surface_terms_curvilinear}`). -/
noncomputable def dgsemSurfTermDir (α : Fin 2) (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin (P + 1) → (Fin m → ℝ)) (idx : Fin 2 → Fin (P + 1)) : Fin m → ℝ :=
  let other := if α = 0 then idx 1 else idx 0
  let sideTerm (s : Fin 2) := let n := outwardNormal2D Ja α s idx
    (ω (idx α))⁻¹ • (fNumDir (q idx) (qExt s other) n + (2⁻¹ : ℝ) • ∑ l : Fin 2, n l •
      (HSurf l (q idx) (qExt s other) *ᵥ (g l (qExt s other) - g l (q idx))) -
      ∑ l : Fin 2, n l • f l (q idx))
  if idx α = 0 then sideTerm 0 else if idx α = Fin.last P then sideTerm 1 else 0
theorem dgsemSurfTermDir_def (α : Fin 2) (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin (P + 1) → (Fin m → ℝ)) :
    dgsemSurfTermDir Ja f g fNumDir HSurf ω α q qExt = fun idx ↦
      let other := if α = 0 then idx 1 else idx 0
      let sideTerm (s : Fin 2) := let n := outwardNormal2D Ja α s idx
        (ω (idx α))⁻¹ • (fNumDir (q idx) (qExt s other) n + (2⁻¹ : ℝ) • ∑ l : Fin 2, n l •
          (HSurf l (q idx) (qExt s other) *ᵥ (g l (qExt s other) - g l (q idx))) -
          ∑ l : Fin 2, n l • f l (q idx))
      if idx α = 0 then sideTerm 0 else if idx α = Fin.last P then sideTerm 1 else 0 := by rfl
@[simp, grind =] theorem dgsemSurfTermDir_apply (α : Fin 2)
    (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ)) (qExt : Fin 2 → Fin (P + 1) → (Fin m → ℝ))
    (idx : Fin 2 → Fin (P + 1)) : dgsemSurfTermDir Ja f g fNumDir HSurf ω α q qExt idx =
      let other := if α = 0 then idx 1 else idx 0
      let sideTerm (s : Fin 2) := let n := outwardNormal2D Ja α s idx
        (ω (idx α))⁻¹ • (fNumDir (q idx) (qExt s other) n + (2⁻¹ : ℝ) • ∑ l : Fin 2, n l •
          (HSurf l (q idx) (qExt s other) *ᵥ (g l (qExt s other) - g l (q idx))) -
          ∑ l : Fin 2, n l • f l (q idx))
      if idx α = 0 then sideTerm 0 else if idx α = Fin.last P then sideTerm 1 else 0 := by rfl

/-- Total curvilinear DGSEM surface operator `\mathrm{SURF}` summed over `α : Fin 2`. -/
noncomputable def dgsemSurfTerm (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ)) (idx : Fin 2 → Fin (P + 1)) : Fin m → ℝ :=
  ∑ α : Fin 2, dgsemSurfTermDir Ja f g fNumDir HSurf ω α q (qExt α) idx
theorem dgsemSurfTerm_def (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ)) :
    dgsemSurfTerm Ja f g fNumDir HSurf ω q qExt =
      fun idx ↦ ∑ α : Fin 2, dgsemSurfTermDir Ja f g fNumDir HSurf ω α q (qExt α) idx := by rfl
@[simp, grind =] theorem dgsemSurfTerm_apply (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ)) (idx : Fin 2 → Fin (P + 1)) :
    dgsemSurfTerm Ja f g fNumDir HSurf ω q qExt idx =
      ∑ α : Fin 2, dgsemSurfTermDir Ja f g fNumDir HSurf ω α q (qExt α) idx := by rfl

private lemma tensorInner_dgsemSurfTermDir (hP : 1 ≤ P) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (α : Fin 2) (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin (P + 1) → (Fin m → ℝ)) :
    tensorInner (gllRefWeights P) (fun idx ↦ w (q idx))
        (dgsemSurfTermDir Ja f g fNumDir HSurf (gllRefWeights P) α q qExt) =
      ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        (w (q (faceNode2D P α side j)) ⬝ᵥ (fNumDir (q (faceNode2D P α side j)) (qExt side j)
            (outwardNormal2D Ja α side (faceNode2D P α side j)) + (2⁻¹ : ℝ) • ∑ l : Fin 2,
            outwardNormal2D Ja α side (faceNode2D P α side j) l •
              (HSurf l (q (faceNode2D P α side j)) (qExt side j) *ᵥ
                (g l (qExt side j) - g l (q (faceNode2D P α side j))))) -
          ∑ l : Fin 2, outwardNormal2D Ja α side (faceNode2D P α side j) l *
            (w (q (faceNode2D P α side j)) ⬝ᵥ f l (q (faceNode2D P α side j)))) := by
  have h0L := fin_zero_ne_last hP
  let rhs (side : Fin 2) (j : Fin (P + 1)) := let p := faceNode2D P α side j
    w (q p) ⬝ᵥ (fNumDir (q p) (qExt side j) (outwardNormal2D Ja α side p) + (2⁻¹ : ℝ) • ∑ l,
      outwardNormal2D Ja α side p l • (HSurf l (q p) (qExt side j) *ᵥ
        (g l (qExt side j) - g l (q p)))) - ∑ l, outwardNormal2D Ja α side p l *
      (w (q p) ⬝ᵥ f l (q p))
  have hdot (side : Fin 2) (j : Fin (P + 1)) : tensorWeight (gllRefWeights P)
      (faceNode2D P α side j) * (w (q (faceNode2D P α side j)) ⬝ᵥ dgsemSurfTermDir Ja f g
        fNumDir HSurf (gllRefWeights P) α q qExt (faceNode2D P α side j)) =
      gllRefWeights P j * rhs side j := by
    have hwt : tensorWeight (gllRefWeights P) (faceNode2D P α side j) =
        gllRefWeights P j * gllRefWeights P (if side = 0 then 0 else Fin.last P) := by
      rcases fin_two_cases α with rfl | rfl
      · simp [tensorWeight_apply, Fin.prod_univ_two, mul_comm]
      · simp [tensorWeight_apply, Fin.prod_univ_two]
    have hother : (if α = 0 then faceNode2D P α side j 1 else faceNode2D P α side j 0) = j := by
      fin_cases α <;> simp [faceNode2D]
    rw [dgsemSurfTermDir_apply]; dsimp only; rw [hother, faceNode2D_self, hwt]
    rcases fin_two_cases side with rfl | rfl <;>
      simp only [↓reduceIte, one_ne_zero, h0L.symm, dotProduct_smul, smul_eq_mul, dotProduct_sub,
        dotProduct_sum] <;>
      rw [mul_assoc, mul_inv_cancel_left₀ (gllRefWeights_pos hP _).ne']
  have hz (α : Fin 2) (idx : Fin 2 → Fin (P + 1)) (a : idx α ≠ 0) (b : idx α ≠ Fin.last P) :
      dgsemSurfTermDir Ja f g fNumDir HSurf (gllRefWeights P) α q qExt idx = 0 := by
    rw [dgsemSurfTermDir_apply]; dsimp only
    rw [ite_eq_right_iff.mpr (absurd · a), ite_eq_right_iff.mpr (absurd · b)]
  rw [tensorInner_def, sum_fin2_pi, Fin.sum_univ_two]; rcases fin_two_cases α with rfl | rfl
  · rw [sum_endpoints_add hP _ fun i h0 hL ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hz 0 ![i, j] h0 hL, dotProduct_zero, mul_zero]]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [show ![0, j] = faceNode2D P 0 0 j from by ext β; fin_cases β <;> rfl]; exact hdot 0 j
    · rw [show ![Fin.last P, j] = faceNode2D P 0 1 j from by ext β; fin_cases β <;> rfl]
      exact hdot 1 j
  · rw [Finset.sum_comm, sum_endpoints_add hP _ fun j h0 hL ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [hz 1 ![i, j] h0 hL, dotProduct_zero, mul_zero]]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [show ![j, 0] = faceNode2D P 1 0 j from by ext β; fin_cases β <;> rfl]; exact hdot 0 j
    · rw [show ![j, Fin.last P] = faceNode2D P 1 1 j from by ext β; fin_cases β <;> rfl]
      exact hdot 1 j

/-- Contracts `dgsemSurfTerm` with the entropy variables `w (q idx)` against the tensor-product
GLL weights, reducing the element surface integral to the boundary face quadrature sum. -/
theorem tensorInner_dgsemSurfTerm (hP : 1 ≤ P) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ)) :
    tensorInner (gllRefWeights P) (fun idx ↦ w (q idx))
        (dgsemSurfTerm Ja f g fNumDir HSurf (gllRefWeights P) q qExt) =
      ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        (w (q (faceNode2D P α side j)) ⬝ᵥ (fNumDir (q (faceNode2D P α side j)) (qExt α side j)
            (outwardNormal2D Ja α side (faceNode2D P α side j)) + (2⁻¹ : ℝ) • ∑ l : Fin 2,
            outwardNormal2D Ja α side (faceNode2D P α side j) l •
              (HSurf l (q (faceNode2D P α side j)) (qExt α side j) *ᵥ
                (g l (qExt α side j) - g l (q (faceNode2D P α side j))))) -
          ∑ l : Fin 2, outwardNormal2D Ja α side (faceNode2D P α side j) l *
            (w (q (faceNode2D P α side j)) ⬝ᵥ f l (q (faceNode2D P α side j)))) := by
  rw [tensorInner_def]; simp_rw [dgsemSurfTerm_apply, dotProduct_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦
    tensorInner_dgsemSurfTermDir Ja f g fNumDir HSurf hP w α q (qExt α)
end SurfOps

/-! ### 3. Elementwise Entropy Rate Identities and Vector-Invariant Euler Rates -/

section GeneralElem
variable {P m r : ℕ} (hP : 1 ≤ P) {Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ}
  {Ω : Set (Fin m → ℝ)} {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)} {F : Fin 2 → (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {H : Fin 2 → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
  {g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)}
  {FVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
  {HVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
  (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
  (HSurf : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
  {q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ)}
include hP

/-- Elementwise curvilinear DGSEM entropy-rate identity (`\eqref{eq:entropy_rate_element}` and
`\eqref{eq:entropy_rate_faces}`): under discrete metric identities and nonconservative
entropy-conservative volume fluxes `(FVol l, HVol l)`, the pairing of `w (q idx)` with
`dgsemVolTerm + dgsemSurfTerm` reduces to the sum of one-sided face residuals. -/
theorem tensorInner_dgsemVolTerm_add_surfTerm (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ))
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hEC : ∀ l : Fin 2,
      IsNonconsEntropyConservative Ω (f l) (F l) w (H l) (g l) (FVol l) (HVol l))
    (hq : ∀ idx, q idx ∈ Ω) :
    tensorInner (gllRefWeights P) (fun idx ↦ w (q idx))
        (dgsemVolTerm Ja g FVol HVol q +
          dgsemSurfTerm Ja f g fNumDir HSurf (gllRefWeights P) q qExt) =
      ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm w (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf
          (q (faceNode2D P α side j)) (qExt α side j)
          (outwardNormal2D Ja α side (faceNode2D P α side j)) := by
  have hsbp : stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) +
      (stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P))ᵀ =
      Matrix.diagonal (fun i : Fin (P + 1) ↦ sbpBoundaryOp (P + 1) i i) := by
    rw [gll_sbp_identity hP, sbpBoundaryOp_eq_diagonal (by omega)]; ext i j; simp
  have hvol : tensorInner (gllRefWeights P) (fun idx ↦ w (q idx))
      (dgsemVolTerm Ja g FVol HVol q) = ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1),
        gllRefWeights P j * ∑ l : Fin 2, outwardNormal2D Ja α side (faceNode2D P α side j) l *
          F l (q (faceNode2D P α side j)) := by
    rw [dgsemVolTerm_def, tensorInner_curvilinearVolTerm_eq_boundary hsbp
      (sum_gllDiffMatrix_row P) hmetric hEC hq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [sum_sbpBoundary_face2D hP]
    exact Finset.sum_congr rfl fun side _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact congrArg (gllRefWeights P j * ·)
        (Finset.sum_congr rfl fun l _ ↦ by rw [outwardNormal2D_apply, mul_assoc])
  rw [tensorInner_add_right, hvol, tensorInner_dgsemSurfTerm Ja f g fNumDir HSurf hP w q qExt]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun side _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add, nonconsOneSidedFaceTerm_apply]; congr 1
  simp only [fluxPotential_apply, mul_sub, Finset.sum_sub_distrib]; ring

/-- Semidiscrete elementwise entropy rate identity for `\eqref{eq:semi_high_order}`. -/
theorem dgsem_elem_entropy_rate {J : (Fin 2 → Fin (P + 1)) → ℝ}
    {dut : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ)} (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ))
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hEC : ∀ l : Fin 2,
      IsNonconsEntropyConservative Ω (f l) (F l) w (H l) (g l) (FVol l) (HVol l))
    (hq : ∀ idx, q idx ∈ Ω)
    (hsde : ∀ idx, J idx • dut idx + dgsemVolTerm Ja g FVol HVol q idx +
      dgsemSurfTerm Ja f g fNumDir HSurf (gllRefWeights P) q qExt idx = 0) :
    tensorInner (gllRefWeights P) (fun idx ↦ w (q idx)) (fun idx ↦ J idx • dut idx) =
      -∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm w (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf
          (q (faceNode2D P α side j)) (qExt α side j)
          (outwardNormal2D Ja α side (faceNode2D P α side j)) := by
  have hneg : (fun idx ↦ J idx • dut idx) = -(dgsemVolTerm Ja g FVol HVol q +
      dgsemSurfTerm Ja f g fNumDir HSurf (gllRefWeights P) q qExt) := by
    ext idx c; have h := congr_fun (hsde idx) c
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    linarith
  rw [hneg, ← neg_one_smul ℝ, tensorInner_smul_right, neg_one_mul,
    tensorInner_dgsemVolTerm_add_surfTerm hP fNumDir HSurf qExt hmetric hEC hq]
end GeneralElem

/-- Elementwise thermodynamic entropy rate specialization for 2D vector-invariant Euler. -/
theorem dgsem_elem_thermoEntropy_rate {P : ℕ} (hP : 1 ≤ P) {cp cv p0 : ℝ} (hcp : cv < cp)
    (hp0 : 0 < p0) {J : (Fin 2 → Fin (P + 1)) → ℝ}
    {Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ}
    (fNumDir : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (HSurf : Fin 2 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ)
    {q dut : (Fin 2 → Fin (P + 1)) → (Fin 5 → ℝ)}
    (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin 5 → ℝ))
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hq : ∀ idx, q idx ∈ admissibleAugSet2D)
    (hsde : ∀ idx, J idx • dut idx + dgsemVolTerm Ja (viPhysNonconsVec cp cv p0)
        etecFlux (etecNonconsMat cp) q idx + dgsemSurfTerm Ja viPhysFlux
          (viPhysNonconsVec cp cv p0) fNumDir HSurf (gllRefWeights P) q qExt idx = 0) :
    tensorInner (gllRefWeights P) (fun idx ↦ thermoEntropyVars cp cv p0 (q idx))
        (fun idx ↦ J idx • dut idx) =
      -∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (thermoEntropyVars cp cv p0) (fun _ _ ↦ 0)
          (viPhysNonconsVec cp cv p0) fNumDir HSurf (q (faceNode2D P α side j)) (qExt α side j)
          (outwardNormal2D Ja α side (faceNode2D P α side j)) := by
  rw [dgsem_elem_entropy_rate hP fNumDir HSurf qExt hmetric
    (fun l ↦ isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 l) hq hsde]
  simp only [nonconsOneSidedFaceTerm_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun j _ ↦ congrArg (gllRefWeights P j * ·) (congrArg (_ - ·)
      (Finset.sum_congr rfl fun l _ ↦ by rw [fluxPotential_thermoEntropy2D cp cv p0 l (hq _)])))

/-- Elementwise total energy rate specialization for 2D vector-invariant Euler. -/
theorem dgsem_elem_totalEnergy_rate {P : ℕ} (hP : 1 ≤ P) {cp cv p0 : ℝ} (hcv : 0 < cv)
    (hcp : cv < cp) (hp0 : 0 < p0) {J : (Fin 2 → Fin (P + 1)) → ℝ}
    {Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ}
    (fNumDir : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (HSurf : Fin 2 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ)
    {q dut : (Fin 2 → Fin (P + 1)) → (Fin 5 → ℝ)}
    (qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin 5 → ℝ))
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hq : ∀ idx, q idx ∈ admissibleAugSet2D)
    (hsde : ∀ idx, J idx • dut idx + dgsemVolTerm Ja (viPhysNonconsVec cp cv p0)
        etecFlux (etecNonconsMat cp) q idx + dgsemSurfTerm Ja viPhysFlux
          (viPhysNonconsVec cp cv p0) fNumDir HSurf (gllRefWeights P) q qExt idx = 0) :
    tensorInner (gllRefWeights P) (fun idx ↦ totalEnergyEntropyVars cp cv p0 (q idx))
        (fun idx ↦ J idx • dut idx) =
      -∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (totalEnergyEntropyVars cp cv p0) totalEnergyPotential2D
          (viPhysNonconsVec cp cv p0) fNumDir HSurf (q (faceNode2D P α side j)) (qExt α side j)
          (outwardNormal2D Ja α side (faceNode2D P α side j)) := by
  rw [dgsem_elem_entropy_rate hP fNumDir HSurf qExt hmetric
    (fun l ↦ isNonconsEntropyConservative_etecFlux_totalEnergy hcv hcp hp0 l) hq hsde]
  simp only [nonconsOneSidedFaceTerm_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun j _ ↦ congrArg (gllRefWeights P j * ·) (congrArg (_ - ·)
      (Finset.sum_congr rfl fun l _ ↦ by rw [fluxPotential_totalEnergy2D hcv hcp hp0 l (hq _)])))

private lemma hasDerivAt_dgsem_mesh_entropy {E P : ℕ}
    (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ) (U : (Fin 5 → ℝ) → ℝ) (w : (Fin 5 → ℝ) → Fin 5 → ℝ)
    (R : Fin E → ℝ) (u : Fin E → ℝ → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ) (t : ℝ)
    (hfderiv : ∀ e idx, HasFDerivAt U (∑ i : Fin 5, w (u e t idx) i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) (u e t idx))
    (hfderiv_eq : ∀ q0 dq, (∑ i : Fin 5,
      w q0 i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) dq = w q0 ⬝ᵥ dq)
    (hdu : ∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) t)
    (hrate : ∀ e, tensorInner (gllRefWeights P) (fun idx ↦ w (u e t idx))
      (fun idx ↦ J e idx • dut e idx) = -R e) :
    HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
        (fun idx ↦ U (u e τ idx))) (-∑ e : Fin E, R e) t := by
  rw [← Finset.sum_neg_distrib]; refine HasDerivAt.fun_sum fun e _ ↦ ?_
  rw [← hrate e]; simpa only [tensorScalarInner_def, tensorInner_def] using
    HasDerivAt.fun_sum fun idx _ ↦ show HasDerivAt (fun τ ↦ tensorWeight (gllRefWeights P) idx *
        (J e idx * U (u e τ idx))) (tensorWeight (gllRefWeights P) idx * (w (u e t idx) ⬝ᵥ
          (J e idx • dut e idx))) t from (((hfderiv e idx).comp_hasDerivAt t (hdu e idx))
      |>.congr_deriv (hfderiv_eq _ _) |>.const_mul (J e idx) |>.const_mul
        (tensorWeight (gllRefWeights P) idx)).congr_deriv (by rw [dotProduct_smul, smul_eq_mul])

section GlobalTimeDeriv
variable {E P : ℕ} (hP : 1 ≤ P) {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
  (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ) (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
  (fNumDir : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 2 → ℝ) → Fin 5 → ℝ)
  (HSurf : Fin 2 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ)
  (u : Fin E → ℝ → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
  (dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
  (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ) (t : ℝ)
  (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
  (hu_adm : ∀ e idx, u e t idx ∈ admissibleAugSet2D)
  (hdu : ∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) t)
  (hsde : ∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0)
      etecFlux (etecNonconsMat cp) (u e t) idx + dgsemSurfTerm (Ja e) viPhysFlux
        (viPhysNonconsVec cp cv p0) fNumDir HSurf (gllRefWeights P) (u e t) (qExt e) idx = 0)
include hP hcv hcp hp0 hmetric hu_adm hdu hsde

/-- Genuine time-derivative identity for the total discrete thermodynamic entropy
`∑ e, ⟨J e, U_{ρs}(u e τ)⟩_ω` across a multi-element curvilinear DGSEM mesh. -/
theorem hasDerivAt_dgsem_thermoEntropy :
    HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
        (fun idx ↦ thermoEntropy2D cp cv p0 (u e τ idx)))
      (-∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (thermoEntropyVars cp cv p0) (fun _ _ ↦ 0)
          (viPhysNonconsVec cp cv p0) fNumDir HSurf (u e t (faceNode2D P α side j))
          (qExt e α side j) (outwardNormal2D (Ja e) α side (faceNode2D P α side j))) t :=
  hasDerivAt_dgsem_mesh_entropy J (thermoEntropy2D cp cv p0) (thermoEntropyVars cp cv p0) _ u dut
    t (fun e idx ↦ hasFDerivAt_thermoEntropy2D hcv hcp hp0 (hu_adm e idx))
    (thermoEntropy2D_fderiv_apply cp cv p0) hdu fun e ↦ dgsem_elem_thermoEntropy_rate hP hcp hp0
      fNumDir HSurf (qExt e) (hmetric e) (hu_adm e) (hsde e)

/-- Genuine time-derivative identity for the total discrete energy
`∑ e, ⟨J e, U_{ρE}(u e τ)⟩_ω` across a multi-element curvilinear DGSEM mesh. -/
theorem hasDerivAt_dgsem_totalEnergy :
    HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
        (fun idx ↦ totalEnergy2D cp cv p0 (u e τ idx)))
      (-∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (totalEnergyEntropyVars cp cv p0) totalEnergyPotential2D
          (viPhysNonconsVec cp cv p0) fNumDir HSurf (u e t (faceNode2D P α side j))
          (qExt e α side j) (outwardNormal2D (Ja e) α side (faceNode2D P α side j))) t :=
  hasDerivAt_dgsem_mesh_entropy J (totalEnergy2D cp cv p0) (totalEnergyEntropyVars cp cv p0) _ u
    dut t (fun e idx ↦ hasFDerivAt_totalEnergy2D hcv hcp hp0 (hu_adm e idx))
    (totalEnergy2D_fderiv_apply cp cv p0) hdu fun e ↦ dgsem_elem_totalEnergy_rate hP hcv hcp hp0
      fNumDir HSurf (qExt e) (hmetric e) (hu_adm e) (hsde e)
end GlobalTimeDeriv

/-! ### 4. Multi-Element Face Pairing, Global Entropy Rates, and Well-Balancedness -/

/-- Multi-element interior face pairing (`\eqref{eq:interface_pairing}`): under an interior
face-node involution `mate` preserving quadrature weights, flipping outward normals, and
matching traces, twice the sum of one-sided face residuals over interior face nodes equals minus
the directional generalized Tadmor sum. -/
theorem sum_interior_face_pairing {E P m r : ℕ} (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (ψ : Fin 2 → (Fin m → ℝ) → ℝ)
    (g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ))
    (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
    (HSurf : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
    (q : Fin E → (Fin 2 → Fin (P + 1)) → (Fin m → ℝ))
    (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ))
    (hmate_mem : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false →
      isBdry ((mate x).1, (mate x).2.1, (mate x).2.2.1) = false)
    (hmate_invol : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false → mate (mate x) = x)
    (hmate_wt : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false →
      gllRefWeights P (mate x).2.2.2 = gllRefWeights P x.2.2.2)
    (hmate_norm : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false →
      outwardNormal2D (Ja (mate x).1) (mate x).2.1 (mate x).2.2.1 (faceNode2D P (mate x).2.1
        (mate x).2.2.1 (mate x).2.2.2) = -outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
          (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
    (hmate_trace : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false → qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
      q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
    (hfNum_flip : ∀ uL uR n, fNumDir uR uL (-n) = -fNumDir uL uR n)
    (hHSurf_sym : ∀ l uL uR, HSurf l uR uL = HSurf l uL uR) :
    2 * ∑ x ∈ Finset.univ.filter (fun x : Fin E × Fin 2 × Fin 2 × Fin (P + 1) ↦
        isBdry (x.1, x.2.1, x.2.2.1) = false), gllRefWeights P x.2.2.2 *
      nonconsOneSidedFaceTerm w ψ g fNumDir HSurf (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
        (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
          (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) =
    -∑ x ∈ Finset.univ.filter (fun x : Fin E × Fin 2 × Fin 2 × Fin (P + 1) ↦
        isBdry (x.1, x.2.1, x.2.2.1) = false), gllRefWeights P x.2.2.2 *
      ((w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) - w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ
          fNumDir (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) -
        ((2⁻¹ : ℝ) • (w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) +
          w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ (∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1
            x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2) l • (HSurf l (q x.1 (faceNode2D P x.2.1
              x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) *ᵥ (g l (qExt x.1 x.2.1 x.2.2.1
                x.2.2.2) - g l (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))))) -
        ∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)
          l * (ψ l (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) -
            ψ l (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)))) := by
  let S := Finset.univ.filter fun x : Fin E × Fin 2 × Fin 2 × Fin (P + 1) ↦
    isBdry (x.1, x.2.1, x.2.2.1) = false
  let uL (x : Fin E × Fin 2 × Fin 2 × Fin (P + 1)) := q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)
  let uR (x : Fin E × Fin 2 × Fin 2 × Fin (P + 1)) := qExt x.1 x.2.1 x.2.2.1 x.2.2.2
  let n (x : Fin E × Fin 2 × Fin 2 × Fin (P + 1)) :=
    outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)
  let T (x : Fin E × Fin 2 × Fin 2 × Fin (P + 1)) :=
    gllRefWeights P x.2.2.2 * nonconsOneSidedFaceTerm w ψ g fNumDir HSurf (uL x) (uR x) (n x)
  have hmem {x} (hx : x ∈ S) : mate x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmate_mem x (Finset.mem_filter.mp hx).2⟩
  have hinvol {x} (hx : x ∈ S) : mate (mate x) = x := hmate_invol x (Finset.mem_filter.mp hx).2
  have hsum_mate : ∑ x ∈ S, T (mate x) = ∑ x ∈ S, T x := Finset.sum_nbij mate (fun _ hx ↦ hmem hx)
    (fun x hx y hy h ↦ by
      rw [← hinvol (Finset.mem_coe.mp hx), ← hinvol (Finset.mem_coe.mp hy), h])
    (fun x hx ↦ ⟨mate x, Finset.mem_coe.mpr (hmem (Finset.mem_coe.mp hx)),
      hinvol (Finset.mem_coe.mp hx)⟩) fun _ _ ↦ rfl
  have hpair (x) (hx : x ∈ S) : T x + T (mate x) = -(gllRefWeights P x.2.2.2 *
      ((w (uR x) - w (uL x)) ⬝ᵥ fNumDir (uL x) (uR x) (n x) - ((2⁻¹ : ℝ) •
        (w (uL x) + w (uR x))) ⬝ᵥ (∑ l : Fin 2, n x l • (HSurf l (uL x) (uR x) *ᵥ
          (g l (uR x) - g l (uL x)))) - ∑ l : Fin 2, n x l * (ψ l (uR x) - ψ l (uL x)))) := by
    have hxf := (Finset.mem_filter.mp hx).2
    have hL' : uL (mate x) = uR x := (hmate_trace x hxf).symm
    have hR' : uR (mate x) = uL x := by
      simp only [uR, uL, hmate_trace (mate x) (hmate_mem x hxf), hmate_invol x hxf]
    have hTmate : T (mate x) = gllRefWeights P x.2.2.2 *
        nonconsOneSidedFaceTerm w ψ g fNumDir HSurf (uR x) (uL x) (-n x) := by
      simp only [T, hmate_wt x hxf, hL', hR']; rw [show n (mate x) = -n x from hmate_norm x hxf]
    rw [hTmate, ← mul_add,
      nonconsOneSidedFaceTerm_add_flip (hfNum_flip _ _ _) (fun l ↦ hHSurf_sym l _ _), mul_neg]
  rw [two_mul]; nth_rw 2 [← hsum_mate]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpair, Finset.sum_neg_distrib]

section GlobalEntropyRates
variable {E P m r : ℕ} (hP : 1 ≤ P) (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
  (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
  {Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ} {Ω : Set (Fin m → ℝ)}
  {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)} {F : Fin 2 → (Fin m → ℝ) → ℝ}
  {w : (Fin m → ℝ) → (Fin m → ℝ)} {H : Fin 2 → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
  {g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)} {FVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Fin m → ℝ}
  {HVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
  (fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ))
  (HSurf : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ)
  {q : Fin E → (Fin 2 → Fin (P + 1)) → (Fin m → ℝ)}
  (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ))
  (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
  (hEC : ∀ l : Fin 2, IsNonconsEntropyConservative Ω (f l) (F l) w (H l) (g l) (FVol l) (HVol l))
  (hq : ∀ e idx, q e idx ∈ Ω) (hmate_mem : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false →
    isBdry ((mate x).1, (mate x).2.1, (mate x).2.2.1) = false)
  (hmate_invol : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false → mate (mate x) = x)
  (hmate_wt : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false →
    gllRefWeights P (mate x).2.2.2 = gllRefWeights P x.2.2.2)
  (hmate_norm : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false →
    outwardNormal2D (Ja (mate x).1) (mate x).2.1 (mate x).2.2.1 (faceNode2D P (mate x).2.1
      (mate x).2.2.1 (mate x).2.2.2) = -outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
        (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
  (hmate_trace : ∀ x, isBdry (x.1, x.2.1, x.2.2.1) = false → qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
    q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
  (hfNum_flip : ∀ uL uR n, fNumDir uR uL (-n) = -fNumDir uL uR n)
  (hHSurf_sym : ∀ l uL uR, HSurf l uR uL = HSurf l uL uR)
include hP hmetric hEC hq hmate_mem hmate_invol hmate_wt hmate_norm hmate_trace hfNum_flip
  hHSurf_sym

private lemma dgsem_global_face_decomp :
    -∑ e : Fin E, tensorInner (gllRefWeights P) (fun idx ↦ w (q e idx))
        (dgsemVolTerm (Ja e) g FVol HVol (q e) +
          dgsemSurfTerm (Ja e) f g fNumDir HSurf (gllRefWeights P) (q e) (qExt e)) =
      (2⁻¹ : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : Fin E × Fin 2 × Fin 2 × Fin (P + 1) ↦
          isBdry (x.1, x.2.1, x.2.2.1) = false), gllRefWeights P x.2.2.2 *
          ((w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) -
              w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ
            fNumDir (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
              (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
              (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) -
            ((2⁻¹ : ℝ) • (w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) +
              w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ (∑ l : Fin 2,
                outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2) l •
                  (HSurf l (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
                    (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) *ᵥ (g l (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) -
                      g l (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))))) -
            ∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1
              x.2.2.2) l * (fluxPotential (f l) (F l) w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) -
                fluxPotential (f l) (F l) w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)))) -
        ∑ x ∈ Finset.univ.filter (fun x : Fin E × Fin 2 × Fin 2 × Fin (P + 1) ↦
          isBdry (x.1, x.2.1, x.2.2.1) = true), gllRefWeights P x.2.2.2 *
            nonconsOneSidedFaceTerm w (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf
              (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
              (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) := by
  let T (x : Fin E × Fin 2 × Fin 2 × Fin (P + 1)) := gllRefWeights P x.2.2.2 *
    nonconsOneSidedFaceTerm w (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf
      (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
      (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
  have hvol_surf : (∑ e : Fin E, tensorInner (gllRefWeights P) (fun idx ↦ w (q e idx))
      (dgsemVolTerm (Ja e) g FVol HVol (q e) + dgsemSurfTerm (Ja e) f g fNumDir HSurf
        (gllRefWeights P) (q e) (qExt e))) = ∑ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), T x := by
    simp_rw [tensorInner_dgsemVolTerm_add_surfTerm hP fNumDir HSurf (qExt _) (hmetric _) hEC
      (hq _), Fintype.sum_prod_type]; rfl
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin E × Fin 2 × Fin 2 × Fin (P + 1)))
    (fun x ↦ isBdry (x.1, x.2.1, x.2.2.1) = false) T).symm
  simp only [Bool.not_eq_false] at hsplit
  have hpair := sum_interior_face_pairing isBdry mate Ja w
    (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf q qExt
    hmate_mem hmate_invol hmate_wt hmate_norm hmate_trace hfNum_flip hHSurf_sym
  rw [hvol_surf, hsplit]; linarith

/-- Global multi-element curvilinear DGSEM entropy stability
(`\eqref{eq:entropy_rate_global}`). -/
theorem dgsem_global_entropy_rate_le_zero
    (hES_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      (w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) - w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ
          fNumDir (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) -
        ((2⁻¹ : ℝ) • (w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) +
          w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ (∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1
            x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2) l • (HSurf l (q x.1 (faceNode2D P x.2.1
              x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) *ᵥ (g l (qExt x.1 x.2.1 x.2.2.1
                x.2.2.2) - g l (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))))) ≤
        ∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)
          l * (fluxPotential (f l) (F l) w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) -
            fluxPotential (f l) (F l) w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))))
    (hES_bdry : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = true →
      0 ≤ nonconsOneSidedFaceTerm w (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf
        (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
        (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) :
    -∑ e : Fin E, tensorInner (gllRefWeights P) (fun idx ↦ w (q e idx))
        (dgsemVolTerm (Ja e) g FVol HVol (q e) +
          dgsemSurfTerm (Ja e) f g fNumDir HSurf (gllRefWeights P) (q e) (qExt e)) ≤ 0 := by
  rw [dgsem_global_face_decomp hP isBdry mate fNumDir HSurf qExt hmetric hEC hq
    hmate_mem hmate_invol hmate_wt hmate_norm hmate_trace hfNum_flip hHSurf_sym]
  refine sub_nonpos.mpr (le_trans ?_ (Finset.sum_nonneg fun x hx ↦
    mul_nonneg (gllRefWeights_pos hP x.2.2.2).le (hES_bdry x (Finset.mem_filter.mp hx).2)))
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun x hx ↦
    mul_nonpos_of_nonneg_of_nonpos (gllRefWeights_pos hP x.2.2.2).le
      (sub_nonpos.mpr (hES_int x (Finset.mem_filter.mp hx).2)))

/-- Global multi-element curvilinear DGSEM entropy conservation (including periodic meshes). -/
theorem dgsem_global_entropy_rate_eq_zero
    (hEC_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      (w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) - w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ
          fNumDir (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) -
        ((2⁻¹ : ℝ) • (w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) +
          w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ (∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1
            x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2) l • (HSurf l (q x.1 (faceNode2D P x.2.1
              x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) *ᵥ (g l (qExt x.1 x.2.1 x.2.2.1
                x.2.2.2) - g l (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))))) =
        ∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)
          l * (fluxPotential (f l) (F l) w (qExt x.1 x.2.1 x.2.2.1 x.2.2.2) -
            fluxPotential (f l) (F l) w (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))))
    (hEC_bdry : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = true →
      nonconsOneSidedFaceTerm w (fun l u ↦ fluxPotential (f l) (F l) w u) g fNumDir HSurf
        (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) (qExt x.1 x.2.1 x.2.2.1 x.2.2.2)
        (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) = 0) :
    -∑ e : Fin E, tensorInner (gllRefWeights P) (fun idx ↦ w (q e idx))
        (dgsemVolTerm (Ja e) g FVol HVol (q e) +
          dgsemSurfTerm (Ja e) f g fNumDir HSurf (gllRefWeights P) (q e) (qExt e)) = 0 := by
  rw [dgsem_global_face_decomp hP isBdry mate fNumDir HSurf qExt hmetric hEC hq
    hmate_mem hmate_invol hmate_wt hmate_norm hmate_trace hfNum_flip hHSurf_sym]
  rw [Finset.sum_eq_zero (fun x hx ↦ by rw [hEC_int x (Finset.mem_filter.mp hx).2, sub_self,
      mul_zero]), mul_zero, zero_sub, neg_eq_zero,
    Finset.sum_eq_zero (fun x hx ↦ by rw [hEC_bdry x (Finset.mem_filter.mp hx).2, mul_zero])]
end GlobalEntropyRates

/-- Elementwise curvilinear DGSEM hydrostatic well-balancedness reduction: when volume fluxes
are well-balanced on `S`, `f l = 0`, and surface fluxes `(fNumDir, HSurf)` vanish on `S` jumps,
both `dgsemVolTerm` and `dgsemSurfTerm` vanish identically. -/
theorem dgsem_elem_wellBalanced_of_rest {P m r : ℕ} {ω : Fin (P + 1) → ℝ}
    {Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ} {S : Set (Fin m → ℝ)}
    {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)} {g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)}
    {FVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HVol : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    {fNumDir : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → (Fin m → ℝ)}
    {HSurf : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    {q : (Fin 2 → Fin (P + 1)) → (Fin m → ℝ)} {qExt : Fin 2 → Fin 2 → Fin (P + 1) → (Fin m → ℝ)}
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (hq : ∀ idx, q idx ∈ S) (hqExt : ∀ α side j, qExt α side j ∈ S)
    (hwbVol : ∀ l : Fin 2, ∀ uL ∈ S, ∀ uR ∈ S,
      FVol l uL uR + (2⁻¹ : ℝ) • (HVol l uL uR *ᵥ (g l uR - g l uL)) = f l uL)
    (hf_zero : ∀ l : Fin 2, ∀ u ∈ S, f l u = 0)
    (hfNum_zero : ∀ uL ∈ S, ∀ uR ∈ S, ∀ n : Fin 2 → ℝ, fNumDir uL uR n = 0)
    (hHSurf_zero : ∀ l : Fin 2, ∀ uL ∈ S, ∀ uR ∈ S, HSurf l uL uR *ᵥ (g l uR - g l uL) = 0) :
    dgsemVolTerm Ja g FVol HVol q = 0 ∧ dgsemSurfTerm Ja f g fNumDir HSurf ω q qExt = 0 := by
  refine ⟨curvilinearVolTerm_eq_zero_of_wellBalanced (sum_gllDiffMatrix_row P) hmetric hq hwbVol,
    ?_⟩
  ext idx c; rw [Pi.zero_apply, dgsemSurfTerm_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_; rw [dgsemSurfTermDir_apply]; dsimp only
  let other := if α = 0 then idx 1 else idx 0
  have hside (s : Fin 2) : ((ω (idx α))⁻¹ • (fNumDir (q idx) (qExt α s other)
      (outwardNormal2D Ja α s idx) + (2⁻¹ : ℝ) • ∑ l : Fin 2, outwardNormal2D Ja α s idx l •
        (HSurf l (q idx) (qExt α s other) *ᵥ (g l (qExt α s other) - g l (q idx))) -
      ∑ l : Fin 2, outwardNormal2D Ja α s idx l • f l (q idx))) c = 0 := by
    simp [hfNum_zero _ (hq idx) _ (hqExt α s other) _,
      hHSurf_zero _ _ (hq idx) _ (hqExt α s other), hf_zero _ _ (hq idx)]
  by_cases h0 : idx α = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; exact hside 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; by_cases hL : idx α = Fin.last P
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hL h]; exact hside 1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL]; rfl

/-! ### 5. Remark 7.2: Upper-Triangular Reduction of Nonconservative Volume Terms -/

/-- Skew-symmetry of the curvilinear nonconservative two-point kernel along any coordinate
slice. -/
theorem curvilinearNonconsKernel_skew {P : ℕ} (cp cv p0 : ℝ)
    (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ) (α l : Fin 2) (c : Fin 5)
    (slice : Fin (P + 1) → Fin 2 → Fin (P + 1))
    (q : (Fin 2 → Fin (P + 1)) → (Fin 5 → ℝ)) (s k : Fin (P + 1)) :
    ((Ja α l (slice k) + Ja α l (slice s)) / 2) * (etecNonconsMat cp l (q (slice k))
        (q (slice s)) *ᵥ (viPhysNonconsVec cp cv p0 l (q (slice s)) -
          viPhysNonconsVec cp cv p0 l (q (slice k)))) c =
      -(((Ja α l (slice s) + Ja α l (slice k)) / 2) * (etecNonconsMat cp l (q (slice s))
        (q (slice k)) *ᵥ (viPhysNonconsVec cp cv p0 l (q (slice k)) -
          viPhysNonconsVec cp cv p0 l (q (slice s)))) c) := by
  have hH : etecNonconsMat cp l (q (slice k)) (q (slice s)) =
      etecNonconsMat cp l (q (slice s)) (q (slice k)) := by
    rw [etecNonconsMat_apply, etecNonconsMat_apply, tecNonconsMat_apply, tecNonconsMat_apply,
      densityWeightedVel_comm 0 (q (slice k)), densityWeightedVel_comm 1 (q (slice k)),
      etecThetaFlux_comm]
  rw [add_comm (Ja α l (slice k)), hH, ← neg_sub (viPhysNonconsVec cp cv p0 l (q (slice k))),
    Matrix.mulVec_neg, Pi.neg_apply, mul_neg]

/-- Upper-triangular reduction (`L891`, Remark 7.2) on any bilinear slice contraction. -/
theorem remark_dgsem_noncons_upper_triangular {P : ℕ} (cp cv p0 : ℝ)
    (A : Fin (P + 1) → Fin (P + 1) → ℝ) (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (α l : Fin 2) (c : Fin 5) (slice : Fin (P + 1) → Fin 2 → Fin (P + 1))
    (q : (Fin 2 → Fin (P + 1)) → (Fin 5 → ℝ)) :
    (∑ s : Fin (P + 1), ∑ k : Fin (P + 1), A s k * (((Ja α l (slice s) + Ja α l (slice k)) / 2) *
        (etecNonconsMat cp l (q (slice s)) (q (slice k)) *ᵥ
          (viPhysNonconsVec cp cv p0 l (q (slice k)) -
            viPhysNonconsVec cp cv p0 l (q (slice s)))) c)) =
      ∑ s : Fin (P + 1), ∑ k ∈ Finset.univ.filter (s < ·), (A s k - A k s) *
        (((Ja α l (slice s) + Ja α l (slice k)) / 2) * (etecNonconsMat cp l (q (slice s))
          (q (slice k)) *ᵥ (viPhysNonconsVec cp cv p0 l (q (slice k)) -
            viPhysNonconsVec cp cv p0 l (q (slice s)))) c) :=
  sum_mul_skew_eq_sum_lt A _ fun s k ↦
    curvilinearNonconsKernel_skew cp cv p0 Ja α l c slice q s k

/-- SBP stiffness contraction specialization of `remark_dgsem_noncons_upper_triangular`. -/
theorem dgsem_noncons_slice_upper_triangular {P : ℕ} (cp cv p0 : ℝ)
    (Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ) (α : Fin 2) (c : Fin 5)
    (idx : Fin 2 → Fin (P + 1)) (q : (Fin 2 → Fin (P + 1)) → (Fin 5 → ℝ)) :
    (∑ s : Fin (P + 1), gllRefWeights P s *
        curvilinearNonconsDiffDir (gllDiffMatrix P) Ja (viPhysNonconsVec cp cv p0)
          (fun l ↦ etecNonconsMat cp l) α q (Function.update idx α s) c) =
      ∑ l : Fin 2, ∑ s : Fin (P + 1), ∑ k ∈ Finset.univ.filter (s < ·),
        (stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) s k -
          stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) k s) *
          (((Ja α l (Function.update idx α s) + Ja α l (Function.update idx α k)) / 2) *
            (etecNonconsMat cp l (q (Function.update idx α s)) (q (Function.update idx α k)) *ᵥ
              (viPhysNonconsVec cp cv p0 l (q (Function.update idx α k)) -
                viPhysNonconsVec cp cv p0 l (q (Function.update idx α s)))) c) := by
  have hdir (s : Fin (P + 1)) : gllRefWeights P s * curvilinearNonconsDiffDir (gllDiffMatrix P) Ja
      (viPhysNonconsVec cp cv p0) (fun l ↦ etecNonconsMat cp l) α q (Function.update idx α s) c =
      ∑ l : Fin 2, ∑ k : Fin (P + 1), stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) s k *
        (((Ja α l (Function.update idx α s) + Ja α l (Function.update idx α k)) / 2) *
          (etecNonconsMat cp l (q (Function.update idx α s)) (q (Function.update idx α k)) *ᵥ
            (viPhysNonconsVec cp cv p0 l (q (Function.update idx α k)) -
              viPhysNonconsVec cp cv p0 l (q (Function.update idx α s)))) c) := by
    rw [curvilinearNonconsDiffDir_apply, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.update_self, Function.update_idem, stiffnessMatrix_apply]; ring
  simp_rw [hdir]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ remark_dgsem_noncons_upper_triangular cp cv p0
    (fun s k ↦ stiffnessMatrix (gllRefWeights P) (gllDiffMatrix P) s k)
    Ja α l c (Function.update idx α) q

end Papers.arxiv_2610_05820
