module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.RectMatMulCWBlocks
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-Power Coppersmith–Winograd Certificate Weights, Entropies, and Symmetry

This module defines the symbolic certificate quantities for the three-stage fourth-power
Coppersmith–Winograd Laser Method on `(CW_q^3)^{\otimes 4}`:

- Mode-`0`/`1` swap symmetry `swap01` on `cw4Support`, `cw4IntSupport`, `cw2Support`, and
  `cw4Splits`.
- Integer Gibbs weights (`cw4Weight1`, `cw4Weight2`), induced level-2 multiplicities
  (`cw4Level2Weight`), Stage-3 distributions (`cw4Stage3Dist`, `cw4Stage3Factors`), log-dimensions
  (`cw4LnA`, `cw4LnB`), and stage entropies (`cw4H1`, `cw4H2`, `cw4H3`).
- Symmetry identities (`cw4Weight1_swap01`, `cw4Marg1_swap01`, `cw4Level2Weight_swap01`,
  `cw4H2_swap01`) and exact Stage-3 marginal evaluation (`shannonEntropy_stage3_eval`).
-/

namespace Papers.arxiv_2602_11975

public section

/-- Swap modes `0` and `1` on a 3-mode tuple. -/
@[expose] def swap01 {α : Type*} (v : Fin 3 → α) : Fin 3 → α := ![v 1, v 0, v 2]

theorem swap01_eq {α : Type*} (v : Fin 3 → α) : swap01 v = ![v 1, v 0, v 2] := rfl

theorem swap01_involutive {α : Type*} (v : Fin 3 → α) : swap01 (swap01 v) = v := by
  funext j; fin_cases j <;> rfl

theorem swap01_inj {α : Type*} : Function.Injective (swap01 (α := α)) := fun v₁ v₂ h => by
  rw [← swap01_involutive v₁, ← swap01_involutive v₂, h]

theorem swap01_cw4Support {v : Fin 3 → Fin 9} (hv : v ∈ cw4Support) : swap01 v ∈ cw4Support := by
  have h := mem_cw4Support.mp hv
  rw [mem_cw4Support]
  simp only [swap01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; omega

theorem swap01_cw4IntSupport {v : Fin 3 → Fin 9} (hv : v ∈ cw4IntSupport) :
    swap01 v ∈ cw4IntSupport := by
  obtain ⟨hv4, h0, h1, h2⟩ := mem_cw4IntSupport.mp hv
  rw [mem_cw4IntSupport]
  exact ⟨swap01_cw4Support hv4, h1, h0, h2⟩

theorem swap01_cw2Support {v : Fin 3 → Fin 5} (hv : v ∈ cw2Support) : swap01 v ∈ cw2Support := by
  have h := mem_cw2Support.mp hv
  rw [mem_cw2Support]
  simp only [swap01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; omega

theorem swap01_cw4Splits {v : Fin 3 → Fin 9} {w : Fin 3 → Fin 5} (hw : w ∈ cw4Splits v) :
    swap01 w ∈ cw4Splits (swap01 v) := by
  obtain ⟨hw2, h0, h1, h2, r0, r1, r2⟩ := mem_cw4Splits.mp hw
  rw [mem_cw4Splits]
  exact ⟨swap01_cw2Support hw2, h1, h0, h2, r1, r0, r2⟩

/-- Stage-1 integer Gibbs weight on `v : cw4Support`. -/
@[expose] def cw4Weight1 (a4 : Fin 3 → Fin 9 → ℕ) (v : cw4Support) : ℕ :=
  a4 0 (v.1 0) * a4 1 (v.1 1) * a4 2 (v.1 2)

/-- Stage-1 total integer weight `D₄`. -/
@[expose] def cw4Weight1Tot (a4 : Fin 3 → Fin 9 → ℕ) : ℕ :=
  ∑ v : cw4Support, cw4Weight1 a4 v

/-- Stage-1 probability weight on `v : cw4Support`. -/
@[expose] noncomputable def cw4Prob1 (a4 : Fin 3 → Fin 9 → ℕ) (v : cw4Support) : ℝ :=
  (cw4Weight1 a4 v : ℝ) / (cw4Weight1Tot a4 : ℝ)

/-- Stage-1 marginal distribution on mode `j : Fin 3`. -/
@[expose] noncomputable def cw4Marg1 (a4 : Fin 3 → Fin 9 → ℕ) (j : Fin 3) (b : Fin 9) : ℝ :=
  ((∑ v : cw4Support with v.1 j = b, cw4Weight1 a4 v : ℕ) : ℝ) / (cw4Weight1Tot a4 : ℝ)

/-- Stage-2 integer Gibbs weight on split `w : cw4Splits v.1` inside interior block `v`. -/
@[expose] def cw4Weight2 (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (v : cw4IntSupport) (w : cw4Splits v.1) : ℕ :=
  amid v 0 (w.1 0) * amid v 1 (w.1 1) * amid v 2 (w.1 2)

/-- Stage-2 total integer weight `D_mid(v)` for interior block `v`. -/
@[expose] def cw4Weight2Tot (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (v : cw4IntSupport) : ℕ :=
  ∑ w : cw4Splits v.1, cw4Weight2 amid v w

/-- Stage-2 marginal distribution on mode `j` for interior block `v`. -/
@[expose] noncomputable def cw4Marg2 (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (v : cw4IntSupport) (j : Fin 3) (b : Fin 5) : ℝ :=
  ((∑ w : cw4Splits v.1 with w.1 j = b, cw4Weight2 amid v w : ℕ) : ℝ) /
    (cw4Weight2Tot amid v : ℝ)

/-- Induced fractional multiplicity of level-2 block `u : cw2Support` per copy of `cw4Tensor`. -/
@[expose] noncomputable def cw4Level2Weight (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (u : cw2Support) : ℝ :=
  ∑ v : cw4IntSupport, cw4Prob1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
    (((∑ w : cw4Splits v.1, cw4Weight2 amid v w *
        ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 = u.1 then 1 else 0)) : ℕ) : ℝ) /
      (cw4Weight2Tot amid v : ℝ))

/-- Stage-3 3-outcome marginal distribution `(p/2, 1 - p, p/2)` from positive integers `(a, b)`. -/
@[expose] noncomputable def cw4Stage3Dist (a b : ℕ) : Fin 3 → ℝ :=
  ![(a : ℝ) / (2 * ((a : ℝ) + (b : ℝ))), (b : ℝ) / ((a : ℝ) + (b : ℝ)),
    (a : ℝ) / (2 * ((a : ℝ) + (b : ℝ)))]

/-- Stage-3 integer Gibbs factors for `(1,1,2)`, `(2,1,1)`, and `(1,2,1)`. -/
@[expose] def cw4Stage3Factors (pa pb ra rb : ℕ) (r : Fin 3) : Fin 3 → Fin 3 → ℕ :=
  match r with
  | 0 => fun j => match j with | 0 => ![1, 1, 1] | 1 => ![1, 1, 1] | 2 => ![pa, pb, pa]
  | 1 => fun j => match j with | 0 => ![ra, rb, ra] | 1 => ![1, 1, 1] | 2 => ![1, 1, 1]
  | 2 => fun j => match j with | 0 => ![1, 1, 1] | 1 => ![ra, rb, ra] | 2 => ![1, 1, 1]

/-- Stage-4 log-dimension `lnA` (shared dimension between modes `0` and `1`). -/
@[expose] noncomputable def cw4LnA (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) : ℝ :=
  (∑ v : cw4Support with v.1 2 = 0, cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ)) +
  (∑ u : cw2Support with u.1 2 = 0,
      cw4Level2Weight a4 amid u * Real.log (cw2Coeff q (u.1 0).1 : ℝ)) +
  (cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * ((pa : ℝ) / ((pa : ℝ) + (pb : ℝ))) +
    (cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
      cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) *
      ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ)))) * Real.log (q : ℝ)

/-- Stage-4 log-dimension `lnB` (shared dimension on `(2, 0)` and `(1, 2)`). -/
@[expose] noncomputable def cw4LnB (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) : ℝ :=
  (∑ v : cw4Support with v.1 1 = 0 ∧ v.1 2 ≠ 0,
      cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ)) +
  (∑ u : cw2Support with u.1 1 = 0 ∧ u.1 2 ≠ 0,
      cw4Level2Weight a4 amid u * Real.log (cw2Coeff q (u.1 0).1 : ℝ)) +
  (cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * ((pb : ℝ) / ((pa : ℝ) + (pb : ℝ))) +
    cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ * ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ))) +
    cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ * ((ra : ℝ) / ((ra : ℝ) + (rb : ℝ)))) *
    Real.log (q : ℝ)

/-- Stage-1 entropy in bits on mode `j`. -/
@[expose] noncomputable def cw4H1 (a4 : Fin 3 → Fin 9 → ℕ) (j : Fin 3) : ℝ :=
  shannonEntropy (cw4Marg1 a4 j)

/-- Stage-2 weighted entropy in bits on mode `j`. -/
@[expose] noncomputable def cw4H2 (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (j : Fin 3) : ℝ :=
  ∑ v : cw4IntSupport,
    cw4Prob1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ * shannonEntropy (cw4Marg2 amid v j)

/-- Stage-3 weighted entropy in bits on mode `j`. -/
@[expose] noncomputable def cw4H3 (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) (j : Fin 3) : ℝ :=
  let w0 := cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩
  let w1 := cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩
  let w2 := cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩
  match j with
  | 0 => w0 + w1 * shannonEntropy (cw4Stage3Dist ra rb) + w2
  | 1 => w0 + w1 + w2 * shannonEntropy (cw4Stage3Dist ra rb)
  | 2 => w0 * shannonEntropy (cw4Stage3Dist pa pb) + w1 + w2

theorem cw4Weight1_eq (a4 : Fin 3 → Fin 9 → ℕ) (v : cw4Support) :
    cw4Weight1 a4 v = a4 0 (v.1 0) * a4 1 (v.1 1) * a4 2 (v.1 2) := rfl

theorem cw4Prob1_eq (a4 : Fin 3 → Fin 9 → ℕ) (v : cw4Support) :
    cw4Prob1 a4 v = (cw4Weight1 a4 v : ℝ) / (cw4Weight1Tot a4 : ℝ) := rfl

theorem cw4Marg1_eq (a4 : Fin 3 → Fin 9 → ℕ) (j : Fin 3) (b : Fin 9) :
    cw4Marg1 a4 j b =
      ((∑ v : cw4Support with v.1 j = b, cw4Weight1 a4 v : ℕ) : ℝ) / (cw4Weight1Tot a4 : ℝ) := rfl

theorem cw4Weight2_eq (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (v : cw4IntSupport) (w : cw4Splits v.1) :
    cw4Weight2 amid v w = amid v 0 (w.1 0) * amid v 1 (w.1 1) * amid v 2 (w.1 2) := rfl

theorem cw4Marg2_eq (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (v : cw4IntSupport) (j : Fin 3) (b : Fin 5) :
    cw4Marg2 amid v j b =
      ((∑ w : cw4Splits v.1 with w.1 j = b, cw4Weight2 amid v w : ℕ) : ℝ) /
        (cw4Weight2Tot amid v : ℝ) := rfl

theorem cw4Level2Weight_eq (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (u : cw2Support) :
    cw4Level2Weight a4 amid u =
      ∑ v : cw4IntSupport, cw4Prob1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
        (((∑ w : cw4Splits v.1, cw4Weight2 amid v w *
            ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 =
              u.1 then 1 else 0)) : ℕ) : ℝ) /
          (cw4Weight2Tot amid v : ℝ)) := rfl

theorem cw4Stage3Dist_eq (a b : ℕ) :
    cw4Stage3Dist a b =
      ![(a : ℝ) / (2 * ((a : ℝ) + (b : ℝ))), (b : ℝ) / ((a : ℝ) + (b : ℝ)),
        (a : ℝ) / (2 * ((a : ℝ) + (b : ℝ)))] := rfl

theorem cw4Stage3Factors_eq (pa pb ra rb : ℕ) (r : Fin 3) :
    cw4Stage3Factors pa pb ra rb r =
      match r with
      | 0 => fun j => match j with | 0 => ![1, 1, 1] | 1 => ![1, 1, 1] | 2 => ![pa, pb, pa]
      | 1 => fun j => match j with | 0 => ![ra, rb, ra] | 1 => ![1, 1, 1] | 2 => ![1, 1, 1]
      | 2 => fun j => match j with | 0 => ![1, 1, 1] | 1 => ![ra, rb, ra] | 2 => ![1, 1, 1] := rfl

theorem cw4LnA_eq (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) :
    cw4LnA q a4 amid pa pb ra rb =
      (∑ v : cw4Support with v.1 2 = 0, cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ)) +
      (∑ u : cw2Support with u.1 2 = 0,
          cw4Level2Weight a4 amid u * Real.log (cw2Coeff q (u.1 0).1 : ℝ)) +
      (cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * ((pa : ℝ) / ((pa : ℝ) + (pb : ℝ))) +
        (cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
          cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) *
          ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ)))) * Real.log (q : ℝ) := rfl

theorem cw4LnB_eq (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) :
    cw4LnB q a4 amid pa pb ra rb =
      (∑ v : cw4Support with v.1 1 = 0 ∧ v.1 2 ≠ 0,
          cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ)) +
      (∑ u : cw2Support with u.1 1 = 0 ∧ u.1 2 ≠ 0,
          cw4Level2Weight a4 amid u * Real.log (cw2Coeff q (u.1 0).1 : ℝ)) +
      (cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ * ((pb : ℝ) / ((pa : ℝ) + (pb : ℝ))) +
        cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ * ((rb : ℝ) / ((ra : ℝ) +
          (rb : ℝ))) +
        cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ * ((ra : ℝ) / ((ra : ℝ) +
          (rb : ℝ)))) *
        Real.log (q : ℝ) := rfl

theorem cw4H1_eq (a4 : Fin 3 → Fin 9 → ℕ) (j : Fin 3) :
    cw4H1 a4 j = shannonEntropy (cw4Marg1 a4 j) := rfl

theorem cw4H2_eq (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (j : Fin 3) :
    cw4H2 a4 amid j = ∑ v : cw4IntSupport,
      cw4Prob1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ * shannonEntropy (cw4Marg2 amid v j) := rfl

theorem cw4H3_zero (a4 : Fin 3 → Fin 9 → ℕ) (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (pa pb ra rb : ℕ) :
    cw4H3 a4 amid pa pb ra rb 0 =
      cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ +
      cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ *
        shannonEntropy (cw4Stage3Dist ra rb) +
      cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ := rfl

theorem cw4H3_one (a4 : Fin 3 → Fin 9 → ℕ) (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (pa pb ra rb : ℕ) :
    cw4H3 a4 amid pa pb ra rb 1 =
      cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ +
      cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
      cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ *
        shannonEntropy (cw4Stage3Dist ra rb) := rfl

theorem cw4H3_two (a4 : Fin 3 → Fin 9 → ℕ) (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (pa pb ra rb : ℕ) :
    cw4H3 a4 amid pa pb ra rb 2 =
      cw4Level2Weight a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ *
        shannonEntropy (cw4Stage3Dist pa pb) +
      cw4Level2Weight a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
      cw4Level2Weight a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ := rfl

theorem cw4Weight1_swap01 {a4 : Fin 3 → Fin 9 → ℕ} (hsym : a4 1 = a4 0) (v : cw4Support) :
    cw4Weight1 a4 ⟨swap01 v.1, swap01_cw4Support v.2⟩ = cw4Weight1 a4 v := by
  simp only [cw4Weight1, swap01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hsym]
  ring

theorem cw4Marg1_swap01 {a4 : Fin 3 → Fin 9 → ℕ} (hsym : a4 1 = a4 0) :
    cw4Marg1 a4 1 = cw4Marg1 a4 0 := by
  funext b; dsimp only [cw4Marg1]; congr 2
  refine Finset.sum_bij (fun v _ => ⟨swap01 v.1, swap01_cw4Support v.2⟩)
    (fun v hv => by simpa [swap01] using hv)
    (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
    (fun v hv => ⟨⟨swap01 v.1, swap01_cw4Support v.2⟩, by simpa [swap01] using hv,
      Subtype.ext (swap01_involutive v.1)⟩)
    (fun v _ => (cw4Weight1_swap01 hsym v).symm)

/-- Helper: `cw4Weight2` invariance under `swap01` for symmetric `amid`. -/
private lemma cw4Weight2_swap01 {amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ}
    (hamid_sym : ∀ v : cw4IntSupport,
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = amid v 1 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 1 = amid v 0 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 2 = amid v 2)
    (v : cw4IntSupport) (w : cw4Splits v.1) :
    cw4Weight2 amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩
      ⟨swap01 w.1, swap01_cw4Splits w.2⟩ = cw4Weight2 amid v w := by
  obtain ⟨h0, h1, h2⟩ := hamid_sym v
  dsimp only [cw4Weight2]
  rw [h0, h1, h2]
  simp only [swap01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma cw4Weight2Tot_swap01 {amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ}
    (hamid_sym : ∀ v : cw4IntSupport,
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = amid v 1 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 1 = amid v 0 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 2 = amid v 2)
    (v : cw4IntSupport) :
    cw4Weight2Tot amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ = cw4Weight2Tot amid v := by
  dsimp only [cw4Weight2Tot]
  refine (Finset.sum_bij (fun w _ => ⟨swap01 w.1, swap01_cw4Splits w.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
    (fun w _ => ⟨⟨swap01 w.1, by
      have hw := swap01_cw4Splits w.2
      rwa [swap01_involutive] at hw⟩, Finset.mem_univ _,
      Subtype.ext (swap01_involutive w.1)⟩)
    (fun w _ => (cw4Weight2_swap01 hamid_sym v w).symm)).symm

theorem cw4Level2Weight_swap01 {a4 : Fin 3 → Fin 9 → ℕ}
    {amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ}
    (ha4_sym : a4 1 = a4 0)
    (hamid_sym : ∀ v : cw4IntSupport,
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = amid v 1 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 1 = amid v 0 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 2 = amid v 2)
    (u : cw2Support) :
    cw4Level2Weight a4 amid ⟨swap01 u.1, swap01_cw2Support u.2⟩ = cw4Level2Weight a4 amid u := by
  dsimp only [cw4Level2Weight]
  refine Finset.sum_bij (fun v _ => ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
    (fun v _ => ⟨⟨swap01 v.1, swap01_cw4IntSupport v.2⟩, Finset.mem_univ _,
      Subtype.ext (swap01_involutive v.1)⟩)
    (fun v _ => ?_)
  have hnum_eq :
      (∑ w : cw4Splits (swap01 v.1), cw4Weight2 amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ w *
        ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem (swap01 v.1) w.1 = u.1 then 1 else 0))) =
      (∑ w : cw4Splits v.1, cw4Weight2 amid v w *
        ((if w.1 = swap01 u.1 then 1 else 0) +
          (if cw4SplitRem v.1 w.1 = swap01 u.1 then 1 else 0))) := by
    refine (Finset.sum_bij (fun w _ => ⟨swap01 w.1, swap01_cw4Splits w.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
      (fun w _ => ⟨⟨swap01 w.1, by
        have hw := swap01_cw4Splits w.2
        rwa [swap01_involutive] at hw⟩, Finset.mem_univ _,
        Subtype.ext (swap01_involutive w.1)⟩)
      (fun w _ => ?_)).symm
    rw [cw4Weight2_swap01 hamid_sym v w]
    have hsw : ∀ x y : Fin 3 → Fin 5, (swap01 x = y ↔ x = swap01 y) := fun x y =>
      ⟨fun h => by rw [← h, swap01_involutive], fun h => by rw [h, swap01_involutive]⟩
    have hrem : cw4SplitRem (swap01 v.1) (swap01 w.1) = swap01 (cw4SplitRem v.1 w.1) := by
      funext j; fin_cases j <;> rfl
    simp only [hrem, hsw w.1 u.1, hsw (cw4SplitRem v.1 w.1) u.1]
  have hp_eq : cw4Prob1 a4 ⟨swap01 v.1, swap01_cw4Support (Finset.mem_filter.mp v.2).1⟩ =
      cw4Prob1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
    dsimp only [cw4Prob1]; rw [cw4Weight1_swap01 ha4_sym ⟨v.1, (Finset.mem_filter.mp v.2).1⟩]
  rw [hp_eq, cw4Weight2Tot_swap01 hamid_sym v, hnum_eq]

theorem cw4H2_swap01 {a4 : Fin 3 → Fin 9 → ℕ}
    {amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ}
    (ha4_sym : a4 1 = a4 0)
    (hamid_sym : ∀ v : cw4IntSupport,
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = amid v 1 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 1 = amid v 0 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 2 = amid v 2) :
    cw4H2 a4 amid 1 = cw4H2 a4 amid 0 := by
  dsimp only [cw4H2]
  refine Finset.sum_bij (fun v _ => ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
    (fun v _ => ⟨⟨swap01 v.1, swap01_cw4IntSupport v.2⟩, Finset.mem_univ _,
      Subtype.ext (swap01_involutive v.1)⟩)
    (fun v _ => ?_)
  have hp : cw4Prob1 a4 ⟨swap01 v.1, swap01_cw4Support (Finset.mem_filter.mp v.2).1⟩ =
      cw4Prob1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ := by
    dsimp only [cw4Prob1]; rw [cw4Weight1_swap01 ha4_sym ⟨v.1, (Finset.mem_filter.mp v.2).1⟩]
  have hm : cw4Marg2 amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = cw4Marg2 amid v 1 := by
    funext b; dsimp only [cw4Marg2]; rw [cw4Weight2Tot_swap01 hamid_sym v]; congr 2
    refine (Finset.sum_bij (fun w _ => ⟨swap01 w.1, swap01_cw4Splits w.2⟩)
      (fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw)
      (fun _ _ _ _ h => Subtype.ext (swap01_inj (congrArg Subtype.val h)))
      (fun w hw => ⟨⟨swap01 w.1, by
        have hw' := swap01_cw4Splits w.2
        rwa [swap01_involutive] at hw'⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw,
        Subtype.ext (swap01_involutive w.1)⟩)
      (fun w _ => (cw4Weight2_swap01 hamid_sym v w).symm)).symm
  rw [hp, hm]

/-- Exact evaluation of the Stage-3 marginal entropies for the 3 interior level-2 blocks. -/
theorem shannonEntropy_stage3_eval (pa pb ra rb : ℕ)
    (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb) :
    let a3 := cw4Stage3Factors pa pb ra rb
    let d3 : ∀ r : Fin 3, cw2IntSupport r → ℕ :=
      fun r w => a3 r 0 (w.1 0) * a3 r 1 (w.1 1) * a3 r 2 (w.1 2)
    let D3 : Fin 3 → ℕ := fun r => ∑ w : cw2IntSupport r, d3 r w
    let P3 : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun r j b => ((∑ w : cw2IntSupport r with w.1 j = b, d3 r w : ℕ) : ℝ) / (D3 r : ℝ)
    D3 0 = 2 * (pa + pb) ∧ D3 1 = 2 * (ra + rb) ∧ D3 2 = 2 * (ra + rb) ∧
    shannonEntropy (P3 0 0) = 1 ∧ shannonEntropy (P3 0 1) = 1 ∧
      shannonEntropy (P3 0 2) = shannonEntropy (cw4Stage3Dist pa pb) ∧
    shannonEntropy (P3 1 0) = shannonEntropy (cw4Stage3Dist ra rb) ∧
      shannonEntropy (P3 1 1) = 1 ∧ shannonEntropy (P3 1 2) = 1 ∧
    shannonEntropy (P3 2 0) = 1 ∧
      shannonEntropy (P3 2 1) = shannonEntropy (cw4Stage3Dist ra rb) ∧
      shannonEntropy (P3 2 2) = 1 := by
  intro a3 d3 D3 P3
  have hsum4 : ∀ (r : Fin 3) (w0 w1 w2 w3 : Fin 3 → Fin 3),
      cw2IntSupport r = {w0, w1, w2, w3} →
      (w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3) →
      D3 r = a3 r 0 (w0 0) * a3 r 1 (w0 1) * a3 r 2 (w0 2) +
        a3 r 0 (w1 0) * a3 r 1 (w1 1) * a3 r 2 (w1 2) +
        a3 r 0 (w2 0) * a3 r 1 (w2 1) * a3 r 2 (w2 2) +
        a3 r 0 (w3 0) * a3 r 1 (w3 1) * a3 r 2 (w3 2) := fun r w0 w1 w2 w3 hsup hne => by
    dsimp only [D3, d3]
    rw [← Finset.sum_subtype (cw2IntSupport r) (fun _ => Iff.rfl)
      (fun w => a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2)), hsup]
    simp only [Finset.mem_insert, Finset.mem_singleton, hne, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    ring
  have hD0 : D3 0 = 2 * (pa + pb) := by
    rw [hsum4 0 ![1, 1, 0] ![0, 0, 2] ![1, 0, 1] ![0, 1, 1] (by decide) (by decide)]
    simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hD1 : D3 1 = 2 * (ra + rb) := by
    rw [hsum4 1 ![0, 1, 1] ![2, 0, 0] ![1, 1, 0] ![1, 0, 1] (by decide) (by decide)]
    simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hD2 : D3 2 = 2 * (ra + rb) := by
    rw [hsum4 2 ![1, 0, 1] ![0, 2, 0] ![1, 1, 0] ![0, 1, 1] (by decide) (by decide)]
    simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hHhalf : shannonEntropy (![(1 / 2 : ℝ), 1 / 2, 0]) = 1 := by
    rw [shannonEntropy_eq_sum, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, neg_zero, add_zero]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hsum_filt : ∀ (r j b : Fin 3),
      (∑ w : cw2IntSupport r with w.1 j = b, d3 r w) =
        ∑ w ∈ (cw2IntSupport r).filter (fun w => w j = b),
          a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) := fun r j b => by
    rw [Finset.sum_filter, ← Finset.sum_subtype (cw2IntSupport r) (fun _ => Iff.rfl)
      (fun w => if w j = b then a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) else 0),
      ← Finset.sum_filter]
  have hpair_half : ∀ (r j : Fin 3) (x y : ℕ), 0 < x → 0 < y → D3 r = 2 * (x + y) →
      (∑ w ∈ (cw2IntSupport r).filter (fun w => w j = 0),
          a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) = x + y) →
      (∑ w ∈ (cw2IntSupport r).filter (fun w => w j = 1),
          a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) = x + y) →
      (cw2IntSupport r).filter (fun w => w j = 2) = ∅ →
      shannonEntropy (P3 r j) = 1 := fun r j x y hx hy hD h0 h1 h2 => by
    suffices hP : P3 r j = ![(1 / 2 : ℝ), 1 / 2, 0] by rw [hP, hHhalf]
    funext b; dsimp only [P3]; rw [hsum_filt, hD]
    have hne : ((x : ℝ) + (y : ℝ)) ≠ 0 := by positivity
    fin_cases b
    · change ((∑ w ∈ (cw2IntSupport r).filter fun w => w j = 0,
        a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) : ℕ) : ℝ) / ((2 * (x + y) : ℕ) : ℝ) = 1 / 2
      rw [h0]; push_cast; field_simp [hne]
    · change ((∑ w ∈ (cw2IntSupport r).filter fun w => w j = 1,
        a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) : ℕ) : ℝ) / ((2 * (x + y) : ℕ) : ℝ) = 1 / 2
      rw [h1]; push_cast; field_simp [hne]
    · change ((∑ w ∈ (cw2IntSupport r).filter fun w => w j = 2,
        a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) : ℕ) : ℝ) / ((2 * (x + y) : ℕ) : ℝ) = 0
      simp [h2]
  have htrip_dist : ∀ (r j : Fin 3) (x y : ℕ), 0 < x → 0 < y → D3 r = 2 * (x + y) →
      (∑ w ∈ (cw2IntSupport r).filter (fun w => w j = 0),
          a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) = x) →
      (∑ w ∈ (cw2IntSupport r).filter (fun w => w j = 1),
          a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) = 2 * y) →
      (∑ w ∈ (cw2IntSupport r).filter (fun w => w j = 2),
          a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) = x) →
      shannonEntropy (P3 r j) = shannonEntropy (cw4Stage3Dist x y) :=
    fun r j x y hx hy hD h0 h1 h2 => by
    suffices hP : P3 r j = cw4Stage3Dist x y by rw [hP]
    funext b; dsimp only [P3, cw4Stage3Dist]; rw [hsum_filt, hD]
    have hne : ((x : ℝ) + (y : ℝ)) ≠ 0 := by positivity
    fin_cases b
    · change ((∑ w ∈ (cw2IntSupport r).filter fun w => w j = 0,
        a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) : ℕ) : ℝ) / ((2 * (x + y) : ℕ) : ℝ) =
        (x : ℝ) / (2 * ((x : ℝ) + (y : ℝ)))
      rw [h0]; push_cast; field_simp [hne]
    · change ((∑ w ∈ (cw2IntSupport r).filter fun w => w j = 1,
        a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) : ℕ) : ℝ) / ((2 * (x + y) : ℕ) : ℝ) =
        (y : ℝ) / ((x : ℝ) + (y : ℝ))
      rw [h1]; push_cast; field_simp [hne]
    · change ((∑ w ∈ (cw2IntSupport r).filter fun w => w j = 2,
        a3 r 0 (w 0) * a3 r 1 (w 1) * a3 r 2 (w 2) : ℕ) : ℝ) / ((2 * (x + y) : ℕ) : ℝ) =
        (x : ℝ) / (2 * ((x : ℝ) + (y : ℝ)))
      rw [h2]; push_cast; field_simp [hne]
  refine ⟨hD0, hD1, hD2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hpair_half 0 0 pa pb hpa hpb hD0
      (by rw [show (cw2IntSupport 0).filter (fun w => w 0 = 0) = {![0, 0, 2], ![0, 1, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 0).filter (fun w => w 0 = 1) = {![1, 1, 0], ![1, 0, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by decide)
  · exact hpair_half 0 1 pa pb hpa hpb hD0
      (by rw [show (cw2IntSupport 0).filter (fun w => w 1 = 0) = {![0, 0, 2], ![1, 0, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 0).filter (fun w => w 1 = 1) = {![1, 1, 0], ![0, 1, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by decide)
  · exact htrip_dist 0 2 pa pb hpa hpb hD0
      (by rw [show (cw2IntSupport 0).filter (fun w => w 2 = 0) = {![1, 1, 0]} by decide,
            Finset.sum_singleton]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 0).filter (fun w => w 2 = 1) = {![1, 0, 1], ![0, 1, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 0).filter (fun w => w 2 = 2) = {![0, 0, 2]} by decide,
            Finset.sum_singleton]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
  · exact htrip_dist 1 0 ra rb hra hrb hD1
      (by rw [show (cw2IntSupport 1).filter (fun w => w 0 = 0) = {![0, 1, 1]} by decide,
            Finset.sum_singleton]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 1).filter (fun w => w 0 = 1) = {![1, 1, 0], ![1, 0, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 1).filter (fun w => w 0 = 2) = {![2, 0, 0]} by decide,
            Finset.sum_singleton]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
  · exact hpair_half 1 1 ra rb hra hrb hD1
      (by rw [show (cw2IntSupport 1).filter (fun w => w 1 = 0) = {![2, 0, 0], ![1, 0, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 1).filter (fun w => w 1 = 1) = {![0, 1, 1], ![1, 1, 0]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by decide)
  · exact hpair_half 1 2 ra rb hra hrb hD1
      (by rw [show (cw2IntSupport 1).filter (fun w => w 2 = 0) = {![2, 0, 0], ![1, 1, 0]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 1).filter (fun w => w 2 = 1) = {![0, 1, 1], ![1, 0, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by decide)
  · exact hpair_half 2 0 ra rb hra hrb hD2
      (by rw [show (cw2IntSupport 2).filter (fun w => w 0 = 0) = {![0, 2, 0], ![0, 1, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 2).filter (fun w => w 0 = 1) = {![1, 0, 1], ![1, 1, 0]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by decide)
  · exact htrip_dist 2 1 ra rb hra hrb hD2
      (by rw [show (cw2IntSupport 2).filter (fun w => w 1 = 0) = {![1, 0, 1]} by decide,
            Finset.sum_singleton]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 2).filter (fun w => w 1 = 1) = {![1, 1, 0], ![0, 1, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 2).filter (fun w => w 1 = 2) = {![0, 2, 0]} by decide,
            Finset.sum_singleton]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
  · exact hpair_half 2 2 ra rb hra hrb hD2
      (by rw [show (cw2IntSupport 2).filter (fun w => w 2 = 0) = {![0, 2, 0], ![1, 1, 0]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by rw [show (cw2IntSupport 2).filter (fun w => w 2 = 1) = {![1, 0, 1], ![0, 1, 1]} by decide,
            Finset.sum_pair (by decide)]
          simp only [a3, cw4Stage3Factors, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      (by decide)

/-- Fiberwise product factorization over a predicate subtype `{t : ι // P (g t)}`. -/
theorem prod_sub_of_count {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (P : α → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (hQP : ∀ a, Q a → P a) (f : α → ℕ) (g : ι → α) (cnt : α → ℕ)
    (hcnt : ∀ a, (Finset.univ.filter fun t : ι => g t = a).card = cnt a) :
    (∏ t : {t : ι // P (g t)}, if Q (g t.1) then f (g t.1) else 1) =
      ∏ a : α with Q a, (f a) ^ cnt a := by
  have hfib : (∏ t : {t : ι // P (g t)}, if Q (g t.1) then f (g t.1) else 1) =
      ∏ a : α, ∏ _t ∈ Finset.univ.filter (fun t : {t : ι // P (g t)} => g t.1 = a),
        if Q a then f a else 1 := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun t : {t : ι // P (g t)} => g t.1)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [hfib, Finset.prod_filter]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hq : Q a
  · simp only [hq, ↓reduceIte, Finset.prod_const]
    congr 1
    have hbij : (Finset.univ.filter fun t : {t : ι // P (g t)} => g t.1 = a).card =
        (Finset.univ.filter fun t : ι => g t = a).card := by
      refine Finset.card_bij (fun t _ => t.1) (fun t ht => by simpa using ht)
        (fun _ _ _ _ h => Subtype.ext h) (fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨t, by rw [ht]; exact hQP a hq⟩, by simpa using ht, rfl⟩
    rw [hbij, hcnt a]
  · simp [hq]

theorem cw4BndDims_fst (q : ℕ) (v : Fin 3 → Fin 9) :
    (cw4BndDims q v).1 = if v 1 = 0 ∧ v 2 ≠ 0 then cw4Coeff q (v 0).1 else 1 := by
  simp only [cw4BndDims_eq]; split_ifs <;> first | rfl | tauto

theorem cw4BndDims_snd_snd (q : ℕ) {v : cw4Support} (hb : v.1 ∉ cw4IntSupport) :
    (cw4BndDims q v.1).2.2 =
      if v.1 0 = 0 ∧ v.1 1 ≠ 0 ∧ v.1 2 ≠ 0 then cw4Coeff q (v.1 1).1 else 1 := by
  simp only [cw4BndDims_eq]
  by_cases h2 : v.1 2 = 0
  · simp [h2]
  · by_cases h1 : v.1 1 = 0
    · simp [h2, h1]
    · have h0 : v.1 0 = 0 := by by_contra h0; exact hb (Finset.mem_filter.mpr ⟨v.2, h0, h1, h2⟩)
      simp [h0, h1, h2]

theorem cw2BndDims_fst (q : ℕ) (u : Fin 3 → Fin 5) :
    (cw2BndDims q u).1 = if u 1 = 0 ∧ u 2 ≠ 0 then cw2Coeff q (u 0).1 else 1 := by
  simp only [cw2BndDims_eq]; split_ifs <;> first | rfl | tauto

theorem cw2BndDims_snd_snd (q : ℕ) {u : cw2Support}
    (hb : ¬ (u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0)) :
    (cw2BndDims q u.1).2.2 =
      if u.1 0 = 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0 then cw2Coeff q (u.1 1).1 else 1 := by
  simp only [cw2BndDims_eq]
  by_cases h2 : u.1 2 = 0
  · simp [h2]
  · by_cases h1 : u.1 1 = 0
    · simp [h2, h1]
    · have h0 : u.1 0 = 0 := by by_contra h0; exact hb ⟨h0, h1, h2⟩
      simp [h0, h1, h2]

/-- Level-2 word induced by a Stage-2 split word `u₂₀`. -/
@[expose] def mkLvl2Word {N2 L2 : ℕ} (eInt : Fin L2 ≃ cw4IntSupport)
    (u₂₀ : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1) :
    Fin N2 × Fin 2 → cw2Support := fun p =>
  match p.2 with
  | 0 => ⟨(u₂₀ p.1).2.1, (Finset.mem_filter.mp (u₂₀ p.1).2.2).1⟩
  | 1 => ⟨cw4SplitRem (eInt (u₂₀ p.1).1).1 (u₂₀ p.1).2.1,
      cw4SplitRem_mem (Finset.mem_filter.mp (eInt (u₂₀ p.1).1).2).1 (u₂₀ p.1).2.2⟩

/-- Boundary predicate for level-2 support vectors. -/
@[expose] def isBnd2 (u : cw2Support) : Prop := ¬ (u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0)

theorem isBnd2_iff (u : cw2Support) : isBnd2 u ↔ ¬ (u.1 0 ≠ 0 ∧ u.1 1 ≠ 0 ∧ u.1 2 ≠ 0) := Iff.rfl

instance instDecidablePredIsBnd2 : DecidablePred isBnd2 := fun u => by
  unfold isBnd2; infer_instance

/-- Fiber cardinality identity for `mkLvl2Word` in Stage 2. -/
theorem card_mkLvl2Word_eq {N2 L2 : ℕ} (eInt : Fin L2 ≃ cw4IntSupport)
    (u₂₀ : Fin N2 → Σ i : Fin L2, cw4Splits (eInt i).1)
    (wcnt : (i : Fin L2) → cw4Splits (eInt i).1 → ℕ)
    (hcnt : ∀ i w, (Finset.univ.filter fun t : Fin N2 => u₂₀ t = ⟨i, w⟩).card = wcnt i w)
    (u : cw2Support) :
    (Finset.univ.filter fun p : Fin N2 × Fin 2 => mkLvl2Word eInt u₂₀ p = u).card =
      ∑ i : Fin L2, ∑ w : cw4Splits (eInt i).1,
        wcnt i w * ((if w.1 = u.1 then 1 else 0) +
          (if cw4SplitRem (eInt i).1 w.1 = u.1 then 1 else 0)) := by
  classical
  have hpart : (Finset.univ.filter fun p : Fin N2 × Fin 2 => mkLvl2Word eInt u₂₀ p = u).card =
      (Finset.univ.filter fun t : Fin N2 => (u₂₀ t).2.1 = u.1).card +
      (Finset.univ.filter fun t : Fin N2 =>
        cw4SplitRem (eInt (u₂₀ t).1).1 (u₂₀ t).2.1 = u.1).card := by
    have h01 : (Finset.univ.filter fun p : Fin N2 × Fin 2 => mkLvl2Word eInt u₂₀ p = u) =
        ((Finset.univ.filter fun t : Fin N2 => (u₂₀ t).2.1 = u.1).image (·, (0 : Fin 2))) ∪
        ((Finset.univ.filter fun t : Fin N2 =>
          cw4SplitRem (eInt (u₂₀ t).1).1 (u₂₀ t).2.1 = u.1).image (·, (1 : Fin 2))) := by
      ext ⟨t, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      fin_cases b
      · constructor
        · intro h; left; exact ⟨t, congrArg Subtype.val h, rfl, rfl⟩
        · rintro (⟨t', ht', rfl, _⟩ | ⟨_, _, _, h01⟩)
          · exact Subtype.ext ht'
          · exact absurd h01 (by decide)
      · constructor
        · intro h; right; exact ⟨t, congrArg Subtype.val h, rfl, rfl⟩
        · rintro (⟨_, _, _, h10⟩ | ⟨t', ht', rfl, _⟩)
          · exact absurd h10 (by decide)
          · exact Subtype.ext ht'
    rw [h01, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    · refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
      exact absurd (Prod.mk.inj h).2 (by decide)
  rw [hpart]
  have hsplit_sum : ∀ P : (Σ i : Fin L2, cw4Splits (eInt i).1) → Prop, [DecidablePred P] →
      (Finset.univ.filter fun t : Fin N2 => P (u₂₀ t)).card =
        ∑ i : Fin L2, ∑ w : cw4Splits (eInt i).1, if P ⟨i, w⟩ then wcnt i w else 0 := fun P _ => by
    have hbi : (Finset.univ.filter fun t : Fin N2 => P (u₂₀ t)) =
        (Finset.univ.filter P).biUnion fun p : Σ i : Fin L2, cw4Splits (eInt i).1 =>
          Finset.univ.filter fun t : Fin N2 => u₂₀ t = p := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨u₂₀ t, h, rfl⟩, fun ⟨p, hp, hEq⟩ => hEq ▸ hp⟩
    rw [hbi, Finset.card_biUnion]
    · simp_rw [hcnt]; rw [Finset.sum_filter, Fintype.sum_sigma]
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_filter.mpr fun t _ h1 h2 => hne (h1.symm.trans h2)
  rw [hsplit_sum (fun p => p.2.1 = u.1), hsplit_sum (fun p => cw4SplitRem (eInt p.1).1 p.2.1 = u.1),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

/-- Exact Stage-3 dimension products for a word `u₃₀` matching the Stage-3 integer Gibbs counts. -/
theorem stage3_dim_prods {q N3 m₀ pa pb ra rb : ℕ} (c3 : Fin 3 → ℕ)
    (u₃₀ : Fin N3 → Σ k : Fin 3, cw2IntSupport k)
    (hcnt : ∀ (k : Fin 3) (w : cw2IntSupport k),
      (Finset.univ.filter fun t : Fin N3 => u₃₀ t = ⟨k, w⟩).card =
        m₀ * (c3 k * (cw4Stage3Factors pa pb ra rb k 0 (w.1 0) *
          cw4Stage3Factors pa pb ra rb k 1 (w.1 1) *
          cw4Stage3Factors pa pb ra rb k 2 (w.1 2)))) :
    let d3L : Fin N3 → ℕ × ℕ × ℕ := fun t => cw2IntSubDims q (u₃₀ t).1 (u₃₀ t).2.1
    (∏ t : Fin N3, (d3L t).2.1) =
        q ^ (m₀ * (c3 0 * (2 * pa) + c3 1 * (2 * rb) + c3 2 * (2 * rb))) ∧
    (∏ t : Fin N3, (d3L t).1) =
        q ^ (m₀ * (c3 0 * (2 * pb) + c3 1 * (2 * rb) + c3 2 * (2 * ra))) ∧
    (∏ t : Fin N3, (d3L t).2.2) =
        q ^ (m₀ * (c3 0 * (2 * pb) + c3 1 * (2 * ra) + c3 2 * (2 * rb))) := by
  classical
  intro d3L
  let a3 := cw4Stage3Factors pa pb ra rb
  have hprod_gen : ∀ proj : ℕ × ℕ × ℕ → ℕ,
      (∏ t : Fin N3, proj (d3L t)) =
        ∏ k : Fin 3, ∏ w : cw2IntSupport k,
          (proj (cw2IntSubDims q k w.1)) ^
            (m₀ * (c3 k * (a3 k 0 (w.1 0) * a3 k 1 (w.1 1) * a3 k 2 (w.1 2)))) := fun proj => by
    rw [← Finset.prod_fiberwise_of_maps_to (g := u₃₀) (fun _ _ => Finset.mem_univ _),
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun w _ => ?_
    have hconst : (∏ t ∈ Finset.univ.filter (fun t => u₃₀ t = ⟨k, w⟩), proj (d3L t)) =
        (proj (cw2IntSubDims q k w.1)) ^ (Finset.univ.filter fun t => u₃₀ t = ⟨k, w⟩).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun t ht => ?_
      dsimp only [d3L]; rw [(Finset.mem_filter.mp ht).2]
    rw [hconst, hcnt k w]
  have hsup0 : cw2IntSupport 0 = {![1, 1, 0], ![0, 0, 2], ![1, 0, 1], ![0, 1, 1]} := by decide
  have hsup1 : cw2IntSupport 1 = {![0, 1, 1], ![2, 0, 0], ![1, 1, 0], ![1, 0, 1]} := by decide
  have hsup2 : cw2IntSupport 2 = {![1, 0, 1], ![0, 2, 0], ![1, 1, 0], ![0, 1, 1]} := by decide
  have hne0 : (![(1 : Fin 3), 1, 0] ≠ ![0, 0, 2] ∧ ![(1 : Fin 3), 1, 0] ≠ ![1, 0, 1] ∧
      ![(1 : Fin 3), 1, 0] ≠ ![0, 1, 1] ∧ ![(0 : Fin 3), 0, 2] ≠ ![1, 0, 1] ∧
      ![(0 : Fin 3), 0, 2] ≠ ![0, 1, 1] ∧ ![(1 : Fin 3), 0, 1] ≠ ![0, 1, 1]) := by decide
  have hne1 : (![(0 : Fin 3), 1, 1] ≠ ![2, 0, 0] ∧ ![(0 : Fin 3), 1, 1] ≠ ![1, 1, 0] ∧
      ![(0 : Fin 3), 1, 1] ≠ ![1, 0, 1] ∧ ![(2 : Fin 3), 0, 0] ≠ ![1, 1, 0] ∧
      ![(2 : Fin 3), 0, 0] ≠ ![1, 0, 1] ∧ ![(1 : Fin 3), 1, 0] ≠ ![1, 0, 1]) := by decide
  have hne2 : (![(1 : Fin 3), 0, 1] ≠ ![0, 2, 0] ∧ ![(1 : Fin 3), 0, 1] ≠ ![1, 1, 0] ∧
      ![(1 : Fin 3), 0, 1] ≠ ![0, 1, 1] ∧ ![(0 : Fin 3), 2, 0] ≠ ![1, 1, 0] ∧
      ![(0 : Fin 3), 2, 0] ≠ ![0, 1, 1] ∧ ![(1 : Fin 3), 1, 0] ≠ ![0, 1, 1]) := by decide
  have hd00 : cw2IntSubDims q 0 ![1, 1, 0] = (1 * 1, q * 1, 1 * 1) := rfl
  have hd01 : cw2IntSubDims q 0 ![0, 0, 2] = (1 * 1, 1 * q, 1 * 1) := rfl
  have hd02 : cw2IntSubDims q 0 ![1, 0, 1] = (q * 1, 1 * 1, 1 * q) := rfl
  have hd03 : cw2IntSubDims q 0 ![0, 1, 1] = (1 * q, 1 * 1, q * 1) := rfl
  have hd10 : cw2IntSubDims q 1 ![0, 1, 1] = (1 * 1, 1 * 1, q * 1) := rfl
  have hd11 : cw2IntSubDims q 1 ![2, 0, 0] = (1 * 1, 1 * 1, 1 * q) := rfl
  have hd12 : cw2IntSubDims q 1 ![1, 1, 0] = (1 * q, q * 1, 1 * 1) := rfl
  have hd13 : cw2IntSubDims q 1 ![1, 0, 1] = (q * 1, 1 * q, 1 * 1) := rfl
  have hd20 : cw2IntSubDims q 2 ![1, 0, 1] = (q * 1, 1 * 1, 1 * 1) := rfl
  have hd21 : cw2IntSubDims q 2 ![0, 2, 0] = (1 * q, 1 * 1, 1 * 1) := rfl
  have hd22 : cw2IntSubDims q 2 ![1, 1, 0] = (1 * 1, q * 1, 1 * q) := rfl
  have hd23 : cw2IntSubDims q 2 ![0, 1, 1] = (1 * 1, 1 * q, q * 1) := rfl
  have ha00 : a3 0 0 1 * a3 0 1 1 * a3 0 2 0 = pa := by dsimp [a3, cw4Stage3Factors]; ring
  have ha01 : a3 0 0 0 * a3 0 1 0 * a3 0 2 2 = pa := by dsimp [a3, cw4Stage3Factors]; ring
  have ha02 : a3 0 0 1 * a3 0 1 0 * a3 0 2 1 = pb := by dsimp [a3, cw4Stage3Factors]; ring
  have ha03 : a3 0 0 0 * a3 0 1 1 * a3 0 2 1 = pb := by dsimp [a3, cw4Stage3Factors]; ring
  have ha10 : a3 1 0 0 * a3 1 1 1 * a3 1 2 1 = ra := by dsimp [a3, cw4Stage3Factors]; ring
  have ha11 : a3 1 0 2 * a3 1 1 0 * a3 1 2 0 = ra := by dsimp [a3, cw4Stage3Factors]; ring
  have ha12 : a3 1 0 1 * a3 1 1 1 * a3 1 2 0 = rb := by dsimp [a3, cw4Stage3Factors]; ring
  have ha13 : a3 1 0 1 * a3 1 1 0 * a3 1 2 1 = rb := by dsimp [a3, cw4Stage3Factors]; ring
  have ha20 : a3 2 0 1 * a3 2 1 0 * a3 2 2 1 = ra := by dsimp [a3, cw4Stage3Factors]; ring
  have ha21 : a3 2 0 0 * a3 2 1 2 * a3 2 2 0 = ra := by dsimp [a3, cw4Stage3Factors]; ring
  have ha22 : a3 2 0 1 * a3 2 1 1 * a3 2 2 0 = rb := by dsimp [a3, cw4Stage3Factors]; ring
  have ha23 : a3 2 0 0 * a3 2 1 1 * a3 2 2 1 = rb := by dsimp [a3, cw4Stage3Factors]; ring
  have hprod_eval : ∀ (proj : ℕ × ℕ × ℕ → ℕ),
      (∏ t : Fin N3, proj (d3L t)) =
        (proj (1 * 1, q * 1, 1 * 1) ^ (m₀ * (c3 0 * pa)) *
          (proj (1 * 1, 1 * q, 1 * 1) ^ (m₀ * (c3 0 * pa)) *
            (proj (q * 1, 1 * 1, 1 * q) ^ (m₀ * (c3 0 * pb)) *
              proj (1 * q, 1 * 1, q * 1) ^ (m₀ * (c3 0 * pb))))) *
        (proj (1 * 1, 1 * 1, q * 1) ^ (m₀ * (c3 1 * ra)) *
          (proj (1 * 1, 1 * 1, 1 * q) ^ (m₀ * (c3 1 * ra)) *
            (proj (1 * q, q * 1, 1 * 1) ^ (m₀ * (c3 1 * rb)) *
              proj (q * 1, 1 * q, 1 * 1) ^ (m₀ * (c3 1 * rb))))) *
        (proj (q * 1, 1 * 1, 1 * 1) ^ (m₀ * (c3 2 * ra)) *
          (proj (1 * q, 1 * 1, 1 * 1) ^ (m₀ * (c3 2 * ra)) *
            (proj (1 * 1, q * 1, 1 * q) ^ (m₀ * (c3 2 * rb)) *
              proj (1 * 1, 1 * q, q * 1) ^ (m₀ * (c3 2 * rb))))) := fun proj => by
    have hsub : ∀ (k : Fin 3) (f : (Fin 3 → Fin 3) → ℕ),
        (∏ w : cw2IntSupport k, f w.1) = ∏ w ∈ cw2IntSupport k, f w := fun k f =>
      (Finset.prod_subtype (cw2IntSupport k) (fun _ => Iff.rfl) f).symm
    rw [hprod_gen proj, Fin.prod_univ_three,
      hsub 0 (fun w => proj (cw2IntSubDims q 0 w) ^
        (m₀ * (c3 0 * (a3 0 0 (w 0) * a3 0 1 (w 1) * a3 0 2 (w 2))))),
      hsub 1 (fun w => proj (cw2IntSubDims q 1 w) ^
        (m₀ * (c3 1 * (a3 1 0 (w 0) * a3 1 1 (w 1) * a3 1 2 (w 2))))),
      hsub 2 (fun w => proj (cw2IntSubDims q 2 w) ^
        (m₀ * (c3 2 * (a3 2 0 (w 0) * a3 2 1 (w 1) * a3 2 2 (w 2))))),
      hsup0, hsup1, hsup2]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, hne0, hne1, hne2,
      or_self, not_false_eq_true, Finset.prod_singleton, hd00, hd01, hd02, hd03, hd10, hd11,
      hd12, hd13, hd20, hd21, hd22, hd23, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha00, ha01, ha02, ha03, ha10,
      ha11, ha12, ha13, ha20, ha21, ha22, ha23]
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod_eval (fun x => x.2.1)]
    simp only [one_mul, mul_one, one_pow, ← pow_add]; congr 1; ring
  · rw [hprod_eval Prod.fst]
    simp only [one_mul, mul_one, one_pow, ← pow_add]; congr 1; ring
  · rw [hprod_eval (fun x => x.2.2)]
    simp only [one_mul, mul_one, one_pow, ← pow_add]; congr 1; ring

/-- Common denominator `L_mid` for all Stage-2 interior block totals. -/
@[expose] def cw4Lmid (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) : ℕ :=
  ∏ v : cw4IntSupport, cw4Weight2Tot amid v

/-- Integer level-2 block multiplicity numerator `cnt2(u)` induced by `(a4, amid)`. -/
@[expose] def cw4Cnt2 (a4 : Fin 3 → Fin 9 → ℕ) (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (u : cw2Support) : ℕ :=
  ∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
    (cw4Lmid amid / cw4Weight2Tot amid v) *
    (∑ w : cw4Splits v.1, cw4Weight2 amid v w *
      ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 = u.1 then 1 else 0)))

theorem cw4Cnt2_eq (a4 : Fin 3 → Fin 9 → ℕ) (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (u : cw2Support) :
    cw4Cnt2 a4 amid u =
      ∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
        (cw4Lmid amid / cw4Weight2Tot amid v) *
        (∑ w : cw4Splits v.1, cw4Weight2 amid v w *
          ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 = u.1 then 1 else 0))) := rfl

/-- Algebraic positivity, symmetry, and sum identities for `cw4Lmid` and `cw4Cnt2`. -/
theorem cw4_cnt2_props (a4 : Fin 3 → Fin 9 → ℕ) (ha4_pos : ∀ j b, 0 < a4 j b)
    (ha4_sym : a4 1 = a4 0) (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ)
    (hamid_pos : ∀ v j b, 0 < amid v j b)
    (hamid_sym : ∀ v : cw4IntSupport,
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 0 = amid v 1 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 1 = amid v 0 ∧
      amid ⟨swap01 v.1, swap01_cw4IntSupport v.2⟩ 2 = amid v 2) :
    (∀ v : cw4Support, 0 < cw4Weight1 a4 v) ∧
    0 < cw4Weight1Tot a4 ∧
    (∀ v : cw4IntSupport, 0 < cw4Weight2Tot amid v) ∧
    0 < cw4Lmid amid ∧
    (∀ v : cw4IntSupport, cw4Weight2Tot amid v ∣ cw4Lmid amid) ∧
    (∀ u : cw2Support,
      (cw4Cnt2 a4 amid u : ℝ) / ((cw4Lmid amid * cw4Weight1Tot a4 : ℕ) : ℝ) =
        cw4Level2Weight a4 amid u) ∧
    (∀ k : Fin 3, 0 < cw4Cnt2 a4 amid ⟨cw2IntVec k, cw2IntVec_mem k⟩) ∧
    (∀ u : cw2Support,
      cw4Cnt2 a4 amid ⟨swap01 u.1, swap01_cw2Support u.2⟩ = cw4Cnt2 a4 amid u) ∧
    (cw4Cnt2 a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ =
      cw4Cnt2 a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) ∧
    ((∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ≤
      cw4Weight1Tot a4) ∧
    ((∑ u : cw2Support, cw4Cnt2 a4 amid u) =
      2 * (cw4Lmid amid * ∑ v : cw4IntSupport,
        cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩)) ∧
    (cw4Cnt2 a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ +
      cw4Cnt2 a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
      cw4Cnt2 a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ ≤
        ∑ u : cw2Support, cw4Cnt2 a4 amid u) := by
  classical
  have hd4_pos : ∀ v : cw4Support, 0 < cw4Weight1 a4 v := fun v =>
    Nat.mul_pos (Nat.mul_pos (ha4_pos 0 _) (ha4_pos 1 _)) (ha4_pos 2 _)
  have hD4_pos : 0 < cw4Weight1Tot a4 := by
    obtain ⟨v₀, hv₀⟩ := cw4Support_nonempty
    exact lt_of_lt_of_le (hd4_pos ⟨v₀, hv₀⟩)
      (Finset.single_le_sum (f := cw4Weight1 a4) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨v₀, hv₀⟩ : cw4Support)))
  have hdmid_pos : ∀ (v : cw4IntSupport) (w : cw4Splits v.1), 0 < cw4Weight2 amid v w := fun v w =>
    Nat.mul_pos (Nat.mul_pos (hamid_pos v 0 _) (hamid_pos v 1 _)) (hamid_pos v 2 _)
  have hDmid_pos : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot amid v := fun v => by
    obtain ⟨w₀, hw₀⟩ := cw4Splits_nonempty (Finset.mem_filter.mp v.2).1
    exact lt_of_lt_of_le (hdmid_pos v ⟨w₀, hw₀⟩)
      (Finset.single_le_sum (f := cw4Weight2 amid v) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨w₀, hw₀⟩ : cw4Splits v.1)))
  have hLmid_pos : 0 < cw4Lmid amid := Finset.prod_pos fun v _ => hDmid_pos v
  have hDmid_dvd : ∀ v : cw4IntSupport, cw4Weight2Tot amid v ∣ cw4Lmid amid := fun v =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  have hcnt2_ratio : ∀ u : cw2Support,
      (cw4Cnt2 a4 amid u : ℝ) / ((cw4Lmid amid * cw4Weight1Tot a4 : ℕ) : ℝ) =
        cw4Level2Weight a4 amid u := fun u => by
    dsimp only [cw4Cnt2, cw4Level2Weight, cw4Prob1]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_div (hDmid_dvd v) (by exact_mod_cast (hDmid_pos v).ne')]
    have hL_ne : (cw4Lmid amid : ℝ) ≠ 0 := by exact_mod_cast hLmid_pos.ne'
    have hD_ne : (cw4Weight1Tot a4 : ℝ) ≠ 0 := by exact_mod_cast hD4_pos.ne'
    have hDm_ne : (cw4Weight2Tot amid v : ℝ) ≠ 0 := by exact_mod_cast (hDmid_pos v).ne'
    field_simp [hL_ne, hD_ne, hDm_ne]
  have hcnt2_int_pos : ∀ k : Fin 3,
      0 < cw4Cnt2 a4 amid ⟨cw2IntVec k, cw2IntVec_mem k⟩ := fun k => by
    let v0 : Fin 3 → Fin 9 := match k with
      | 0 => ![2, 2, 4] | 1 => ![4, 2, 2] | 2 => ![2, 4, 2]
    have hv0 : v0 ∈ cw4IntSupport := by fin_cases k <;> decide
    have hw0 : cw2IntVec k ∈ cw4Splits v0 := by fin_cases k <;> decide
    have hdiv_pos : 0 < cw4Lmid amid / cw4Weight2Tot amid ⟨v0, hv0⟩ :=
      Nat.div_pos (Nat.le_of_dvd hLmid_pos (hDmid_dvd ⟨v0, hv0⟩)) (hDmid_pos ⟨v0, hv0⟩)
    have hinner : 0 < ∑ w : cw4Splits v0, cw4Weight2 amid ⟨v0, hv0⟩ w *
        ((if w.1 = cw2IntVec k then 1 else 0) +
          (if cw4SplitRem v0 w.1 = cw2IntVec k then 1 else 0)) := by
      have hterm := hdmid_pos ⟨v0, hv0⟩ ⟨cw2IntVec k, hw0⟩
      refine lt_of_lt_of_le hterm ?_
      have hle := Finset.single_le_sum
        (f := fun w : cw4Splits v0 => cw4Weight2 amid ⟨v0, hv0⟩ w *
          ((if w.1 = cw2IntVec k then 1 else 0) +
            (if cw4SplitRem v0 w.1 = cw2IntVec k then 1 else 0)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨cw2IntVec k, hw0⟩)
      simp only [↓reduceIte] at hle
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hle
    dsimp only [cw4Cnt2]
    refine lt_of_lt_of_le
      (Nat.mul_pos (Nat.mul_pos (hd4_pos ⟨v0, (Finset.mem_filter.mp hv0).1⟩) hdiv_pos) hinner) ?_
    exact Finset.single_le_sum
      (f := fun v : cw4IntSupport => cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
        (cw4Lmid amid / cw4Weight2Tot amid v) *
        (∑ w : cw4Splits v.1, cw4Weight2 amid v w *
          ((if w.1 = cw2IntVec k then 1 else 0) +
            (if cw4SplitRem v.1 w.1 = cw2IntVec k then 1 else 0))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨v0, hv0⟩)
  have hcnt2_sym : ∀ u : cw2Support,
      cw4Cnt2 a4 amid ⟨swap01 u.1, swap01_cw2Support u.2⟩ = cw4Cnt2 a4 amid u := fun u => by
    have hden_pos : (0 : ℝ) < ((cw4Lmid amid * cw4Weight1Tot a4 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hLmid_pos hD4_pos
    have hreal : (cw4Cnt2 a4 amid ⟨swap01 u.1, swap01_cw2Support u.2⟩ : ℝ) =
        (cw4Cnt2 a4 amid u : ℝ) :=
      (div_left_inj₀ hden_pos.ne').mp
        ((hcnt2_ratio _).trans ((cw4Level2Weight_swap01 ha4_sym hamid_sym u).trans
          (hcnt2_ratio u).symm))
    exact_mod_cast hreal
  have hcnt2_12 : cw4Cnt2 a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ =
      cw4Cnt2 a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ := by
    have hsw : swap01 (cw2IntVec 1) = cw2IntVec 2 := by funext j; fin_cases j <;> rfl
    simpa only [hsw] using (hcnt2_sym ⟨cw2IntVec 1, cw2IntVec_mem 1⟩).symm
  have hsum_le : (∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ≤
      cw4Weight1Tot a4 := by
    dsimp only [cw4Weight1Tot, cw4Weight1]
    rw [← Finset.sum_subtype cw4IntSupport (fun _ => Iff.rfl)
        (fun v => a4 0 (v 0) * a4 1 (v 1) * a4 2 (v 2)),
      ← Finset.sum_subtype cw4Support (fun _ => Iff.rfl)
        (fun v => a4 0 (v 0) * a4 1 (v 1) * a4 2 (v 2))]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_cnt2 : (∑ u : cw2Support, cw4Cnt2 a4 amid u) =
      2 * (cw4Lmid amid * ∑ v : cw4IntSupport,
        cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) := by
    dsimp only [cw4Cnt2]; rw [Finset.sum_comm]
    have hinner : ∀ v : cw4IntSupport,
        (∑ u : cw2Support, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
          (cw4Lmid amid / cw4Weight2Tot amid v) *
          (∑ w : cw4Splits v.1, cw4Weight2 amid v w *
            ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 = u.1 then 1 else 0)))) =
        2 * (cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ * cw4Lmid amid) := fun v => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hw_sum : ∀ w : cw4Splits v.1,
          (∑ u : cw2Support, cw4Weight2 amid v w *
            ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 = u.1 then 1 else 0))) =
          2 * cw4Weight2 amid v w := fun w => by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have h1 : (∑ u : cw2Support, if w.1 = u.1 then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨w.1, (Finset.mem_filter.mp w.2).1⟩]
          · simp
          · intro u _ hu; simp [show w.1 ≠ u.1 from fun h => hu (Subtype.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ u : cw2Support, if cw4SplitRem v.1 w.1 = u.1 then (1 : ℕ) else 0) = 1 := by
          have hmem := cw4SplitRem_mem (Finset.mem_filter.mp v.2).1 w.2
          rw [Finset.sum_eq_single ⟨cw4SplitRem v.1 w.1, hmem⟩]
          · simp
          · intro u _ hu
            simp [show cw4SplitRem v.1 w.1 ≠ u.1 from fun h => hu (Subtype.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]; ring
      simp_rw [hw_sum]; rw [← Finset.mul_sum]
      change cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
          (cw4Lmid amid / cw4Weight2Tot amid v) * (2 * cw4Weight2Tot amid v) = _
      have hmul : (cw4Lmid amid / cw4Weight2Tot amid v) * cw4Weight2Tot amid v = cw4Lmid amid :=
        Nat.div_mul_cancel (hDmid_dvd v)
      calc cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
              (cw4Lmid amid / cw4Weight2Tot amid v) * (2 * cw4Weight2Tot amid v)
          = 2 * (cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ *
              ((cw4Lmid amid / cw4Weight2Tot amid v) * cw4Weight2Tot amid v)) := by ring
        _ = 2 * (cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ * cw4Lmid amid) := by rw [hmul]
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm _ (cw4Lmid amid)]
  have h3_le : cw4Cnt2 a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ +
      cw4Cnt2 a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
      cw4Cnt2 a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ ≤
        ∑ u : cw2Support, cw4Cnt2 a4 amid u := by
    let S : Finset cw2Support :=
      {⟨cw2IntVec 0, cw2IntVec_mem 0⟩, ⟨cw2IntVec 1, cw2IntVec_mem 1⟩,
        ⟨cw2IntVec 2, cw2IntVec_mem 2⟩}
    have hsumS : ∑ u ∈ S, cw4Cnt2 a4 amid u =
        cw4Cnt2 a4 amid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ +
        cw4Cnt2 a4 amid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
        cw4Cnt2 a4 amid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ := by
      dsimp only [S]
      have h01 : (⟨cw2IntVec 0, cw2IntVec_mem 0⟩ : cw2Support) ≠ ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ :=
        by decide
      have h02 : (⟨cw2IntVec 0, cw2IntVec_mem 0⟩ : cw2Support) ≠ ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ :=
        by decide
      have h12 : (⟨cw2IntVec 1, cw2IntVec_mem 1⟩ : cw2Support) ≠ ⟨cw2IntVec 2, cw2IntVec_mem 2⟩ :=
        by decide
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
        or_self, not_false_eq_true, Finset.sum_singleton]; ring
    rw [← hsumS]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  exact ⟨hd4_pos, hD4_pos, hDmid_pos, hLmid_pos, hDmid_dvd, hcnt2_ratio, hcnt2_int_pos,
    hcnt2_sym, hcnt2_12, hsum_le, hsum_cnt2, h3_le⟩

end

end Papers.arxiv_2602_11975
