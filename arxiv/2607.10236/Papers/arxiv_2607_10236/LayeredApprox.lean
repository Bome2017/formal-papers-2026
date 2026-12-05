module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10236.ModGateApprox
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus Polynomial Approximations for Layered Modular Circuits

This module constructs the canonical isomorphism-equivariant integer and torus polynomial
approximations `layeredIntPoly` and `layeredTorusPoly` for `LayeredModularCircuit`s from Sections
3.2, 3.3, and 5 of Krishan and Sarma (`arXiv:2607.10236`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_10236.conjScaleAux`, `Papers.arxiv_2607_10236.conjPolyAux`: recursive
  scale and canonical integer polynomial approximating gate conjunctions across layers.
* `Papers.arxiv_2607_10236.layeredIntScale`, `Papers.arxiv_2607_10236.layeredIntPoly`:
  canonical base-`2` integer polynomial encoding a `LayeredModularCircuit` (Lemma 3.4).
* `Papers.arxiv_2607_10236.layeredTorusPoly`, `Papers.arxiv_2607_10236.layeredTorusPolyAtErr`:
  canonical torus polynomial approximations within `1 / (20 * n)` (Lemma 3.3) and `2 ^ (-e)`
  (Lemma 5.2).

## Main results

* `Papers.arxiv_2607_10236.layeredIntPoly_isIntBaseApprox`,
  `Papers.arxiv_2607_10236.layered_exists_int_poly`: Lemma 3.4.
* `Papers.arxiv_2607_10236.layeredTorusPoly_isTorusApprox`,
  `Papers.arxiv_2607_10236.layered_exists_torus_approx`: Lemma 3.3.
* `Papers.arxiv_2607_10236.layeredIntPoly_map_iso`,
  `Papers.arxiv_2607_10236.layeredTorusPoly_map_iso`: Lemma 3.7.
* `Papers.arxiv_2607_10236.layeredTorusPoly_isGroupSymmetric`: Lemma 3.6.
* `Papers.arxiv_2607_10236.layeredTorusPoly_isSymmetric`: Corollary 1.
* `Papers.arxiv_2607_10236.layered_linear_size_torus_approx`: Lemma 5.2.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 1. Layer-step parameters and growth bounds -/

/-- Amplification exponent `M = 2 * (e + 2) + 3 = 2 * e + 7` at a modular layer. -/
def layerStepAmpExp (e : ℕ) : ℕ :=
  2 * (e + 2) + 3

/-- Uniform `polyNorm1` bound `B₀` for the unlifted layer conjunction polynomial. -/
def layerStepNormB0 (s q e K : ℕ) : ℕ :=
  let M := layerStepAmpExp e
  M * 2 ^ (K + M) * (3 * (s + 2) ^ q) ^ K * (8 * ((s + 2) ^ q) ^ 2) ^ M

/-- Single-layer base-`2` lifting scale `ℓ_step`. -/
def layerStepScale (s q e K : ℕ) : ℕ :=
  let M := layerStepAmpExp e
  baseLiftScale (e + 2) (layerStepNormB0 s q e K) (q.minFac ^ M)

/-- Uniform `polyNorm1` bound `L₁_max` for the lifted polynomial `Q_step`. -/
def layerStepL1Max (s q e K : ℕ) : ℕ :=
  let M := layerStepAmpExp e
  baseLiftNormBound 2 (q.minFac ^ M) (e + 2) (layerStepNormB0 s q e K)

/-- Precision `e'` requested from the lower layers. -/
def layerNextErr (s q e K : ℕ) : ℕ :=
  let ℓ_step := layerStepScale s q e K
  ℓ_step + e + 3 + Nat.log 2 (layerStepL1Max s q e K + 1)

/-- Maximum conjunction arity `K'` requested from the lower layers. -/
def layerNextArity (q e K : ℕ) : ℕ :=
  q * (K + 2 * layerStepAmpExp e)

/-- Recursive scale `ℓ` for conjunctions of `≤ K` gates at layers `≤ r + 1` in a depth-`h` layered
circuit of size `s` and moduli `mods`. -/
def conjScaleAux {h : ℕ} (s : ℕ) (mods : Fin h → ℕ) :
    (r : ℕ) → (_hr : r ≤ h) → (e K : ℕ) → ℕ
  | 0, _, e, _ => e
  | r + 1, hr, e, K =>
      let q := mods ⟨r, hr⟩
      layerStepScale s q e K +
        conjScaleAux s mods r (Nat.le_of_succ_le hr) (layerNextErr s q e K) (layerNextArity q e K)

theorem le_conjScaleAux {h : ℕ} (s : ℕ) (mods : Fin h → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ h) (e K : ℕ), e ≤ conjScaleAux s mods r hr e K
  | 0, _, _, _ => le_rfl
  | r + 1, hr, e, K => by
      simp only [conjScaleAux]
      have : e ≤ layerStepScale s (mods ⟨r, hr⟩) e K := by
        unfold layerStepScale
        exact (Nat.le_add_right e 2).trans (le_baseLiftScale _ _ _)
      omega

theorem layerNextErr_pos (s q e K : ℕ) : 1 ≤ layerNextErr s q e K := by
  unfold layerNextErr
  dsimp only
  omega

private theorem log2_add_two_le (s : ℕ) : s + 2 ≤ 2 ^ (Nat.log 2 (s + 4) + 1) :=
  (by omega : s + 2 < s + 4).le.trans (Nat.lt_pow_succ_log_self (by decide) (s + 4)).le

/-- Key single-step parameter growth bound: `K' + e' ≤ 256 * q * (⌊log₂(s + 4)⌋ + 2) * (K + e)`. -/
theorem layerNext_arity_add_err_le {s q e K : ℕ} (hq : IsPrimePow q) (he : 1 ≤ e) :
    layerNextArity q e K + layerNextErr s q e K ≤
      256 * q * (Nat.log 2 (s + 4) + 2) * (K + e) := by
  set M := layerStepAmpExp e
  have hM_le : M ≤ 9 * e := by change 2 * (e + 2) + 3 ≤ 9 * e; omega
  have hM_ge : 7 ≤ M := by change 7 ≤ 2 * (e + 2) + 3; omega
  have hq_pos : 2 ≤ q := hq.one_lt
  set L := Nat.log 2 (s + 4) + 2
  have hL : 2 ≤ L := by change 2 ≤ Nat.log 2 (s + 4) + 2; omega
  have hqL : 4 ≤ q * L := Nat.mul_le_mul hq_pos hL
  have hs2 : s + 2 ≤ 2 ^ (L - 1) := by simpa [L] using log2_add_two_le s
  have hB : (s + 2) ^ q ≤ 2 ^ (q * (L - 1)) :=
    (Nat.pow_le_pow_left hs2 q).trans_eq (by rw [← pow_mul, mul_comm])
  have hB0 : layerStepNormB0 s q e K ≤ 2 ^ (4 * q * L * (K + M)) := by
    unfold layerStepNormB0
    change M * 2 ^ (K + M) * (3 * (s + 2) ^ q) ^ K * (8 * ((s + 2) ^ q) ^ 2) ^ M ≤ _
    have hM2 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    have h3 : (3 * (s + 2) ^ q) ^ K ≤ 2 ^ (K * (2 + q * (L - 1))) := by
      have hin : 3 * (s + 2) ^ q ≤ 2 ^ (2 + q * (L - 1)) := by
        calc 3 * (s + 2) ^ q ≤ 4 * 2 ^ (q * (L - 1)) := Nat.mul_le_mul (by decide) hB
          _ = 2 ^ (2 + q * (L - 1)) := by rw [pow_add]; rfl
      exact (Nat.pow_le_pow_left hin K).trans_eq (by rw [← pow_mul, mul_comm])
    have h8 : (8 * ((s + 2) ^ q) ^ 2) ^ M ≤ 2 ^ (M * (3 + 2 * q * (L - 1))) := by
      have hin : 8 * ((s + 2) ^ q) ^ 2 ≤ 2 ^ (3 + 2 * q * (L - 1)) := by
        calc 8 * ((s + 2) ^ q) ^ 2 ≤ 8 * (2 ^ (q * (L - 1))) ^ 2 :=
              Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hB 2)
          _ = 2 ^ (3 + 2 * q * (L - 1)) := by
              rw [← pow_mul, show q * (L - 1) * 2 = 2 * q * (L - 1) by ring, pow_add]; rfl
      exact (Nat.pow_le_pow_left hin M).trans_eq (by rw [← pow_mul, mul_comm])
    calc M * 2 ^ (K + M) * (3 * (s + 2) ^ q) ^ K * (8 * ((s + 2) ^ q) ^ 2) ^ M
        ≤ 2 ^ M * 2 ^ (K + M) * 2 ^ (K * (2 + q * (L - 1))) * 2 ^ (M * (3 + 2 * q * (L - 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM2 le_rfl) h3) h8
      _ = 2 ^ (M + (K + M) + K * (2 + q * (L - 1)) + M * (3 + 2 * q * (L - 1))) := by
          simp only [← pow_add]
      _ ≤ 2 ^ (4 * q * L * (K + M)) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have hsub : q * (L - 1) ≤ q * L := Nat.mul_le_mul_left q (Nat.sub_le L 1)
          have hqL : 4 ≤ q * L := Nat.mul_le_mul hq_pos hL
          have hK_term : K * (2 + q * (L - 1)) ≤ 2 * K + K * (q * L) := by
            calc K * (2 + q * (L - 1)) = 2 * K + K * (q * (L - 1)) := by ring
              _ ≤ 2 * K + K * (q * L) := Nat.add_le_add_left (Nat.mul_le_mul_left K hsub) _
          have hM_term : M * (3 + 2 * q * (L - 1)) ≤ 3 * M + 2 * M * (q * L) := by
            calc M * (3 + 2 * q * (L - 1)) = 3 * M + 2 * M * (q * (L - 1)) := by ring
              _ ≤ 3 * M + 2 * M * (q * L) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub) _
          nlinarith
  have hR_le : q.minFac ^ M ≤ 2 ^ (q * M) := by
    have h1 : q.minFac ≤ 2 ^ q := (Nat.minFac_le hq.pos).trans Nat.lt_two_pow_self.le
    exact (Nat.pow_le_pow_left h1 M).trans_eq (pow_mul 2 q M).symm
  have hℓ_step : layerStepScale s q e K ≤ 6 * q * L * (K + M) := by
    have harg : 2 * (layerStepNormB0 s q e K + 1) * q.minFac ^ M + 1 ≤
        2 ^ (5 * q * L * (K + M)) := by
      calc 2 * (layerStepNormB0 s q e K + 1) * q.minFac ^ M + 1
          ≤ 8 * 2 ^ (4 * q * L * (K + M)) * 2 ^ (q * M) := by
            have h1 : 1 ≤ 2 ^ (4 * q * L * (K + M)) := Nat.one_le_pow _ _ (by decide)
            have h2 : 1 ≤ 2 ^ (q * M) := Nat.one_le_pow _ _ (by decide)
            have hm := Nat.mul_le_mul (Nat.add_le_add_right hB0 1) hR_le
            nlinarith
        _ = 2 ^ (3 + 4 * q * L * (K + M) + q * M) := by
            rw [show 8 = 2 ^ 3 by decide, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (5 * q * L * (K + M)) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            have hqLM_ge : 3 + q * M ≤ q * L * M := by
              have h1 : 2 * (q * M) ≤ q * L * M := by
                calc 2 * (q * M) = q * M * 2 := by ring
                  _ ≤ q * M * L := Nat.mul_le_mul_left _ hL
                  _ = q * L * M := by ring
              have h2 : 3 ≤ q * M := by
                calc 3 ≤ 2 * 7 := by decide
                  _ ≤ q * M := Nat.mul_le_mul hq_pos hM_ge
              omega
            have hexp : 5 * q * L * (K + M) =
                4 * q * L * (K + M) + q * L * K + q * L * M := by ring
            omega
    unfold layerStepScale
    refine (baseLiftScale_le_of_pow_bound harg).trans ?_
    have h2e : 2 * (e + 2) + 4 ≤ q * L * (K + M) := by
      have h1 : 2 * (e + 2) + 4 ≤ 2 * M := by change 2 * (e + 2) + 4 ≤ 2 * (2 * (e + 2) + 3); omega
      calc 2 * (e + 2) + 4 ≤ 2 * M := h1
        _ ≤ 4 * (K + M) := by omega
        _ ≤ (q * L) * (K + M) := Nat.mul_le_mul_right _ hqL
    have hexp6 : 6 * q * L * (K + M) = 5 * q * L * (K + M) + q * L * (K + M) := by ring
    omega
  have hL1_log : Nat.log 2 (layerStepL1Max s q e K + 1) ≤ 12 * q * L * (K + M) := by
    set ℓs := layerStepScale s q e K
    have hL1 : layerStepL1Max s q e K + 1 ≤ 2 ^ (12 * q * L * (K + M)) := by
      unfold layerStepL1Max
      refine (baseLiftNormBound_two_add_one_le hB0 hR_le).trans ?_
      have hℓs_eq : baseLiftScale (e + 2) (layerStepNormB0 s q e K) (q.minFac ^ M) = ℓs := rfl
      rw [hℓs_eq]
      refine Nat.pow_le_pow_right (by decide) ?_
      have he7 : e + 7 + q * M ≤ 2 * (q * L * (K + M)) := by
        have h1 : e + 7 ≤ 2 * M := by change e + 7 ≤ 2 * (2 * (e + 2) + 3); omega
        have h2 : 2 * M ≤ q * L * (K + M) := by
          calc 2 * M ≤ 4 * (K + M) := by omega
            _ ≤ (q * L) * (K + M) := Nat.mul_le_mul_right _ hqL
        have h3 : q * M ≤ q * L * (K + M) := by
          calc q * M ≤ q * M * L := Nat.le_mul_of_pos_right _ (by omega)
            _ = q * L * M := by ring
            _ ≤ q * L * (K + M) := Nat.mul_le_mul_left _ (Nat.le_add_left M K)
        omega
      have hexp12 : 12 * q * L * (K + M) =
          6 * q * L * (K + M) + 4 * q * L * (K + M) + 2 * (q * L * (K + M)) := by ring
      omega
    exact (Nat.log_mono_right hL1).trans_eq (Nat.log_pow (by decide) _)
  have herr_le : layerNextErr s q e K ≤ 19 * q * L * (K + M) := by
    unfold layerNextErr
    dsimp only
    have he3 : e + 3 ≤ q * L * (K + M) := by
      have : e + 3 ≤ M := by change e + 3 ≤ 2 * (e + 2) + 3; omega
      calc e + 3 ≤ M := this
        _ ≤ 1 * (K + M) := by omega
        _ ≤ (q * L) * (K + M) := Nat.mul_le_mul_right _ (by omega)
    have hexp19 : 19 * q * L * (K + M) =
        6 * q * L * (K + M) + 12 * q * L * (K + M) + q * L * (K + M) := by ring
    omega
  have har_le : layerNextArity q e K ≤ 2 * q * L * (K + M) := by
    unfold layerNextArity
    change q * (K + 2 * M) ≤ 2 * q * L * (K + M)
    calc q * (K + 2 * M) ≤ q * (2 * (K + M)) := Nat.mul_le_mul_left q (by omega)
      _ = 2 * q * (K + M) * 1 := by ring
      _ ≤ 2 * q * (K + M) * L := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * q * L * (K + M) := by ring
  have hsum : layerNextArity q e K + layerNextErr s q e K ≤ 21 * q * L * (K + M) := by
    linarith [herr_le, har_le]
  have hKM : K + M ≤ 9 * (K + e) := by omega
  calc layerNextArity q e K + layerNextErr s q e K
      ≤ 21 * q * L * (9 * (K + e)) :=
        hsum.trans (Nat.mul_le_mul_left _ hKM)
    _ = 189 * q * L * (K + e) := by ring
    _ ≤ 256 * q * L * (K + e) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-! ### 2. Recursive canonical conjunction polynomials `conjPolyAux` -/

/-- Input variable indices touched by a bottom node `g` (`layer g ≤ 1`) of `C`. -/
def bottomInputVars {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (g : G) : Finset (Fin n) :=
  if C.layer g = 0 then
    univ.filter fun i : Fin n => C.inputs i = g
  else if C.layer g = 1 then
    univ.filter fun i : Fin n => C.inputs i ∈ C.wires g
  else
    ∅

private theorem card_bottomInputVars_le {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {g : G} (hg : C.layer g ≤ 1) :
    #(bottomInputVars C g) ≤ max 1 C.bottomFanIn := by
  unfold bottomInputVars
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hg with h0 | h1
  · rw [ite_eq_left h0]
    obtain ⟨i₀, rfl⟩ := (C.layer_eq_zero_iff g).1 h0
    have hsub : (univ.filter fun i : Fin n => C.inputs i = C.inputs i₀) = {i₀} := by
      ext i; simp [C.inputs.injective.eq_iff]
    rw [hsub, card_singleton]
    exact le_max_left 1 _
  · rw [ite_eq_right (by omega), ite_eq_left h1]
    have hle : #(univ.filter fun i : Fin n => C.inputs i ∈ C.wires g) ≤ #(C.wires g) :=
      Finset.card_le_card_of_injOn C.inputs
        (fun _ hi => (mem_filter.1 hi).2)
        (fun _ _ _ _ hij => C.inputs.injective hij)
    exact hle.trans ((C.wires_of_layer_one g h1).1.trans (le_max_right 1 _))

private theorem eval_bottomInputVars {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {g : G} (hg : C.layer g ≤ 1) (x : Cslib.BitString n) :
    (∀ i ∈ bottomInputVars C g, x i = true) ↔ C.evalNode x g = true := by
  unfold bottomInputVars
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hg with h0 | h1
  · rw [ite_eq_left h0]
    obtain ⟨i₀, rfl⟩ := (C.layer_eq_zero_iff g).1 h0
    simp [C.inputs.injective.eq_iff]
  · rw [ite_eq_right (by omega), ite_eq_left h1, C.evalNode_layer_one x h1, decide_eq_true_eq]
    refine ⟨fun hall g' hg' => ?_, fun hall i hi => ?_⟩
    · have hl0 := (C.wires_of_layer_one g h1).2 g' hg'
      obtain ⟨i, rfl⟩ := (C.layer_eq_zero_iff g').1 hl0
      simpa using hall i (mem_filter.2 ⟨mem_univ i, hg'⟩)
    · simpa using hall (C.inputs i) (mem_filter.1 hi).2

/-- Intermediate polynomial `Q_step : MvPolynomial G ℤ` at layer `r + 1` for `I : Finset G`. -/
noncomputable def layerStepPoly {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (r : ℕ) (hr : r + 1 ≤ h) (e K : ℕ) (I : Finset G) :
    MvPolynomial G ℤ :=
  let s := C.size
  let q := C.layerMod ⟨r, hr⟩
  let M := layerStepAmpExp e
  let B₀ := layerStepNormB0 s q e K
  let I_top := I.filter fun g => C.layer g = r + 2
  let I_low := I.filter fun g => C.layer g ≤ r + 1
  let T₀ : MvPolynomial G ℤ :=
    (∏ u ∈ I_low, MvPolynomial.X u) *
      Polynomial.sumCoeffsBelow M
        (∏ g ∈ I_top, catalanFactor M (1 - finsetPrimePowIndicator q (C.wires g)))
  baseLiftPoly 2 (q.minFac ^ M) (e + 2) B₀ T₀

/-- Recursive canonical integer polynomial approximating the conjunction of `I : Finset G`
(`∀ g ∈ I, C.layer g ≤ r + 1`, `#I ≤ K`) at precision `e` (`main.tex:380-420`). -/
noncomputable def conjPolyAux {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) :
    (r : ℕ) → (_hr : r ≤ h) → (e K : ℕ) → (I : Finset G) → MvPolynomial (Fin n) ℤ
  | 0, _, e, _, I =>
      MvPolynomial.C ((2 ^ e : ℕ) : ℤ) *
        ∏ i ∈ I.biUnion (bottomInputVars C), MvPolynomial.X i
  | r + 1, hr, e, K, I =>
      let s := C.size
      let q := C.layerMod ⟨r, hr⟩
      let ℓ_step := layerStepScale s q e K
      let e' := layerNextErr s q e K
      let K' := layerNextArity q e K
      let ℓ' := conjScaleAux s C.layerMod r (Nat.le_of_succ_le hr) e' K'
      let Q_step := layerStepPoly C r hr e K I
      let offset : ℤ := (2 : ℤ) ^ (ℓ_step + ℓ' - e - 2)
      MvPolynomial.C offset +
        ∑ d ∈ Q_step.support,
          MvPolynomial.C (Q_step.coeff d) *
            conjPolyAux C r (Nat.le_of_succ_le hr) e' K' d.support

/-! ### 3. Variable support, degree bound, correctness, and isomorphism equivariance -/

private def varsBelow {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (L : ℕ) (P : MvPolynomial G ℤ) : Prop :=
  ∀ d ∈ P.support, ∀ u ∈ d.support, C.layer u ≤ L

private theorem varsBelow_C {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (L : ℕ) (a : ℤ) :
    varsBelow C L (MvPolynomial.C a) := by
  intro d hd u hu
  by_cases ha : a = 0
  · subst ha; simp at hd
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
    split_ifs at hd with hd0
    · subst hd0; simp at hu
    · exact absurd rfl hd

private theorem varsBelow_one {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (L : ℕ) :
    varsBelow C L 1 :=
  varsBelow_C C L 1

private theorem varsBelow_X {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {L : ℕ} {g : G} (hg : C.layer g ≤ L) :
    varsBelow C L (MvPolynomial.X g) := by
  intro d hd u hu
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with hdg
  · subst hdg
    rw [Finsupp.mem_support_iff] at hu
    by_cases hug : u = g
    · subst hug; exact hg
    · simp [hug] at hu
  · exact absurd rfl hd

private theorem varsBelow_neg {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} {P : MvPolynomial G ℤ} (hP : varsBelow C L P) :
    varsBelow C L (-P) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd
  have hd' : P.coeff d ≠ 0 := fun h0 => hd (by change -P.coeff d = 0; rw [h0, neg_zero])
  exact hP d (MvPolynomial.mem_support_iff.2 hd')

private theorem varsBelow_add {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} {P Q : MvPolynomial G ℤ}
    (hP : varsBelow C L P) (hQ : varsBelow C L Q) :
    varsBelow C L (P + Q) := by
  intro d hd
  rcases mem_union.1 (MvPolynomial.support_add hd) with hdP | hdQ
  · exact hP d hdP
  · exact hQ d hdQ

private theorem varsBelow_sub {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} {P Q : MvPolynomial G ℤ}
    (hP : varsBelow C L P) (hQ : varsBelow C L Q) :
    varsBelow C L (P - Q) := by
  rw [sub_eq_add_neg]
  exact varsBelow_add hP (varsBelow_neg hQ)

private theorem varsBelow_mul {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} {P Q : MvPolynomial G ℤ}
    (hP : varsBelow C L P) (hQ : varsBelow C L Q) :
    varsBelow C L (P * Q) := by
  intro d hd u hu
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_add.1 (MvPolynomial.support_mul P Q hd)
  rcases mem_union.1 (Finsupp.support_add hu) with hu₁ | hu₂
  · exact hP d₁ hd₁ u hu₁
  · exact hQ d₂ hd₂ u hu₂

private theorem varsBelow_pow {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} {P : MvPolynomial G ℤ}
    (hP : varsBelow C L P) (k : ℕ) :
    varsBelow C L (P ^ k) := by
  induction k with
  | zero => exact varsBelow_one C L
  | succ k ih => rw [pow_succ]; exact varsBelow_mul ih hP

private theorem varsBelow_sum {ι : Type*} {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} (s : Finset ι) {f : ι → MvPolynomial G ℤ}
    (hf : ∀ i ∈ s, varsBelow C L (f i)) :
    varsBelow C L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact varsBelow_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem varsBelow_prod {ι : Type*} {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {C : LayeredModularCircuit n h G} {L : ℕ} (s : Finset ι) {f : ι → MvPolynomial G ℤ}
    (hf : ∀ i ∈ s, varsBelow C L (f i)) :
    varsBelow C L (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact varsBelow_one C L
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact varsBelow_mul (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem layerStepPoly_support_props {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (r : ℕ) (hr : r + 1 ≤ h) (e K : ℕ) {I : Finset G}
    (hI_card : #I ≤ K) {d : G →₀ ℕ} (hd : d ∈ (layerStepPoly C r hr e K I).support) :
    #d.support ≤ layerNextArity (C.layerMod ⟨r, hr⟩) e K ∧
    ∀ u ∈ d.support, C.layer u ≤ r + 1 := by
  set q := C.layerMod ⟨r, hr⟩
  have hq : IsPrimePow q := C.primePow_layerMod ⟨r, hr⟩
  set M := layerStepAmpExp e
  set I_top := I.filter fun g => C.layer g = r + 2
  set I_low := I.filter fun g => C.layer g ≤ r + 1
  have hcard_split : #I_low + #I_top ≤ K := by
    have hdisj : Disjoint I_low I_top :=
      disjoint_filter.2 fun g _ h1 h2 => by omega
    calc #I_low + #I_top = #(I_low ∪ I_top) := (card_union_of_disjoint hdisj).symm
      _ ≤ #I := card_le_card (union_subset (filter_subset _ I) (filter_subset _ I))
      _ ≤ K := hI_card
  have hQ_deg : (layerStepPoly C r hr e K I).totalDegree ≤ layerNextArity q e K := by
    unfold layerStepPoly
    refine (totalDegree_baseLiftPoly_le _ _ _ _ _).trans ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hlow_deg : (∏ u ∈ I_low, (MvPolynomial.X u : MvPolynomial G ℤ)).totalDegree ≤ #I_low := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      exact (sum_le_card_nsmul I_low
        (fun u => (MvPolynomial.X u : MvPolynomial G ℤ).totalDegree) 1
        fun u _ => by simp).trans_eq (by simp)
    have hz_deg : ∀ g ∈ I_top,
        (1 - finsetPrimePowIndicator q (C.wires g)).totalDegree ≤ q - 1 := by
      intro g _
      exact (totalDegree_sub_le _ _).trans
        (max_le (by simp) (totalDegree_finsetPrimePowIndicator_le hq _))
    have htop_deg := totalDegree_sumCoeffsBelow_prod_catalanFactor_le I_top M hz_deg
    have hq_pos : 1 ≤ q := hq.pos
    unfold layerNextArity
    calc _ ≤ #I_low + (q - 1) * (#I_top + 2 * (M - 1)) := add_le_add hlow_deg htop_deg
      _ ≤ 1 * #I_low + q * (#I_top + 2 * M) :=
          add_le_add (by omega) (Nat.mul_le_mul (Nat.sub_le q 1) (by omega))
      _ ≤ q * #I_low + q * (#I_top + 2 * M) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hq_pos) _
      _ = q * (#I_low + #I_top + 2 * M) := by ring
      _ ≤ q * (K + 2 * M) := Nat.mul_le_mul_left q (by omega)
  have hcard_d : #d.support ≤ layerNextArity q e K := by
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hQ_deg)
    rw [Finsupp.sum, card_eq_sum_ones]
    exact Finset.sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hu)
  have hvars : varsBelow C (r + 1) (layerStepPoly C r hr e K I) := by
    have hT₀_vars : varsBelow C (r + 1)
        ((∏ u ∈ I_low, MvPolynomial.X u) * Polynomial.sumCoeffsBelow M
          (∏ g ∈ I_top, catalanFactor M (1 - finsetPrimePowIndicator q (C.wires g)))) := by
      refine varsBelow_mul (varsBelow_prod I_low fun u hu => varsBelow_X C (mem_filter.1 hu).2) ?_
      have hz_vars : ∀ g ∈ I_top,
          varsBelow C (r + 1) (1 - finsetPrimePowIndicator q (C.wires g)) := by
        intro g hg
        have hgl : C.layer g = r + 2 := (mem_filter.1 hg).2
        refine varsBelow_sub (varsBelow_one C _) fun d hd u hu => ?_
        have huw : u ∈ C.wires g := mem_of_mem_support_finsetPrimePowIndicator hd hu
        have hlt := (C.wires_of_layer_ge_two g (by omega) u huw).2
        omega
      have hprod_coeff : ∀ (S : Finset G), (∀ g ∈ S,
            varsBelow C (r + 1) (1 - finsetPrimePowIndicator q (C.wires g))) → ∀ s : ℕ,
          varsBelow C (r + 1)
            ((∏ g ∈ S, catalanFactor M (1 - finsetPrimePowIndicator q (C.wires g))).coeff s) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _ s
          rw [prod_empty, Polynomial.coeff_one]
          split_ifs <;> exact fun d hd => by
            first | exact varsBelow_one C (r + 1) d hd | (simp at hd)
        | insert a S ha ih =>
          intro hS s
          rw [prod_insert ha, Polynomial.coeff_mul]
          refine varsBelow_sum _ fun ij _ => varsBelow_mul ?_
            (ih (fun g hg => hS g (mem_insert_of_mem hg)) ij.2)
          rw [coeff_catalanFactor]
          split_ifs
          · have hza := hS a (mem_insert_self a S)
            refine varsBelow_mul ?_ (varsBelow_pow (varsBelow_sub (varsBelow_pow hza 2) hza) _)
            have hC : Int.castRingHom (MvPolynomial G ℤ) = MvPolynomial.C := RingHom.ext_int _ _
            rw [Polynomial.evalInt, hC,
              Polynomial.eq_X_add_C_of_natDegree_le_one (natDegree_catalanDigit_le ij.1),
              Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
              Polynomial.eval₂_C]
            exact varsBelow_add (varsBelow_mul (varsBelow_C C _ _) hza) (varsBelow_C C _ _)
          · intro m hm; simp at hm
      rw [Polynomial.sumCoeffsBelow]
      exact varsBelow_sum _ fun s _ => hprod_coeff I_top hz_vars s
    unfold layerStepPoly
    dsimp only
    exact fun d hd u hu => hT₀_vars d (mem_support_of_mem_support_baseLiftPoly hd hu) u hu
  exact ⟨hcard_d, hvars d hd⟩

/-- Product of `mods ⟨j, hj⟩` over the first `r` modular layers (`r ≤ h`). -/
def prodLayerModPrefix {h : ℕ} (mods : Fin h → ℕ) : (r : ℕ) → (r ≤ h) → ℕ
  | 0, _ => 1
  | r + 1, hr => prodLayerModPrefix mods r (Nat.le_of_succ_le hr) * mods ⟨r, hr⟩

private theorem prodLayerModPrefix_eq {h : ℕ} (mods : Fin h → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ h), prodLayerModPrefix mods r hr = ∏ i : Fin r, mods ⟨i.1, i.2.trans_le hr⟩
  | 0, _ => by simp [prodLayerModPrefix]
  | r + 1, hr => by
      rw [prodLayerModPrefix, Fin.prod_univ_castSucc, prodLayerModPrefix_eq mods r]
      rfl

theorem prodLayerModPrefix_full {h : ℕ} (mods : Fin h → ℕ) :
    prodLayerModPrefix mods h le_rfl = ∏ j : Fin h, mods j :=
  prodLayerModPrefix_eq mods h le_rfl

/-- Inductive degree bound on `conjPolyAux`. -/
theorem totalDegree_conjPolyAux_le {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) :
    ∀ (r : ℕ) (hr : r ≤ h) {e K : ℕ} (_he : 1 ≤ e) {I : Finset G}
      (_hI_card : #I ≤ K) (_hI_layer : ∀ g ∈ I, C.layer g ≤ r + 1),
      (conjPolyAux C r hr e K I).totalDegree ≤
        max 1 C.bottomFanIn * prodLayerModPrefix C.layerMod r hr * (K + e) *
          (256 * (Nat.log 2 (C.size + 4) + 2)) ^ r
  | 0, _, e, K, _, I, hI_card, hI_layer => by
      simp only [conjPolyAux, prodLayerModPrefix, pow_zero, mul_one]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have hdeg : (∏ i ∈ I.biUnion (bottomInputVars C),
          (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).totalDegree ≤
          #(I.biUnion (bottomInputVars C)) := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        exact (sum_le_card_nsmul (I.biUnion (bottomInputVars C))
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ).totalDegree) 1
          fun i _ => by simp).trans_eq (by simp)
      have hbi : #(I.biUnion (bottomInputVars C)) ≤ #I * max 1 C.bottomFanIn := by
        refine (Finset.card_biUnion_le).trans ?_
        simpa [smul_eq_mul] using sum_le_card_nsmul I (fun g => #(bottomInputVars C g))
          (max 1 C.bottomFanIn) fun g hg => card_bottomInputVars_le C (hI_layer g hg)
      calc _ ≤ #I * max 1 C.bottomFanIn := hdeg.trans hbi
        _ ≤ K * max 1 C.bottomFanIn := Nat.mul_le_mul_right _ hI_card
        _ = max 1 C.bottomFanIn * K := mul_comm _ _
        _ ≤ max 1 C.bottomFanIn * (K + e) := Nat.mul_le_mul_left _ (Nat.le_add_right K e)
  | r + 1, hr, e, K, he, I, hI_card, _ => by
      simp only [conjPolyAux]
      refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _) ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      obtain ⟨hd_card, hd_layer⟩ := layerStepPoly_support_props C r hr e K hI_card hd
      have hih := totalDegree_conjPolyAux_le C r (Nat.le_of_succ_le hr)
        (e := layerNextErr C.size (C.layerMod ⟨r, hr⟩) e K)
        (K := layerNextArity (C.layerMod ⟨r, hr⟩) e K)
        (layerNextErr_pos C.size (C.layerMod ⟨r, hr⟩) e K) hd_card hd_layer
      have hnext := layerNext_arity_add_err_le (s := C.size) (K := K)
        (C.primePow_layerMod ⟨r, hr⟩) he
      refine hih.trans ?_
      set d₀ := max 1 C.bottomFanIn
      set P_r := prodLayerModPrefix C.layerMod r (Nat.le_of_succ_le hr)
      set q := C.layerMod ⟨r, hr⟩
      set B := 256 * (Nat.log 2 (C.size + 4) + 2)
      calc d₀ * P_r * (layerNextArity q e K + layerNextErr C.size q e K) * B ^ r
          ≤ d₀ * P_r * (q * B * (K + e)) * B ^ r := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
            simpa only [B, mul_assoc, mul_left_comm 256 q] using hnext
        _ = d₀ * prodLayerModPrefix C.layerMod (r + 1) hr * (K + e) * B ^ (r + 1) := by
            simp only [prodLayerModPrefix, pow_succ]
            ring

/-- Inductive base-`2` modular correctness of `conjPolyAux`. -/
theorem conjPolyAux_isIntBaseApprox {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) :
    ∀ (r : ℕ) (hr : r ≤ h) {e K : ℕ} (_he : 1 ≤ e) {I : Finset G}
      (_hI_card : #I ≤ K) (_hI_layer : ∀ g ∈ I, C.layer g ≤ r + 1),
      IsIntBaseApprox 2 (conjScaleAux C.size C.layerMod r hr e K) e
        (conjPolyAux C r hr e K I) (fun x => decide (∀ g ∈ I, C.evalNode x g = true))
  | 0, _, e, _, _, I, _, hI_layer => by
      refine ⟨le_rfl, fun a => ⟨0, le_rfl, by positivity, ?_⟩⟩
      simp only [conjPolyAux, conjScaleAux, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_prod, MvPolynomial.eval_X, boolPoint_apply, add_zero]
      have hiff : (∀ i ∈ I.biUnion (bottomInputVars C), a i = true) ↔
          (∀ g ∈ I, C.evalNode a g = true) := by
        simp only [mem_biUnion]
        exact ⟨fun h g hg => (eval_bottomInputVars C (hI_layer g hg) a).1 fun i hi =>
            h i ⟨g, hg, hi⟩,
          fun h i ⟨g, hg, hi⟩ => (eval_bottomInputVars C (hI_layer g hg) a).2 (h g hg) i hi⟩
      by_cases hall : ∀ g ∈ I, C.evalNode a g = true
      · have hprod : (∏ i ∈ I.biUnion (bottomInputVars C), Cslib.BitString.bitVal ℤ (a i)) = 1 :=
          prod_eq_one fun i hi => by simp [hiff.2 hall i hi]
        rw [decide_eq_true hall, Cslib.BitString.bitVal_true, hprod, mul_one, one_mul]
        simp
      · have hnot : ¬ ∀ i ∈ I.biUnion (bottomInputVars C), a i = true := mt hiff.1 hall
        push Not at hnot
        obtain ⟨i, hi, hai⟩ := hnot
        have hprod : (∏ j ∈ I.biUnion (bottomInputVars C), Cslib.BitString.bitVal ℤ (a j)) = 0 :=
          prod_eq_zero hi (by simp [Bool.eq_false_iff.2 hai])
        rw [decide_eq_false hall, Cslib.BitString.bitVal_false, hprod, mul_zero, zero_mul]
  | r + 1, hr, e, K, he, I, hI_card, hI_layer => by
      set s := C.size
      set q := C.layerMod ⟨r, hr⟩
      have hq : IsPrimePow q := C.primePow_layerMod ⟨r, hr⟩
      obtain ⟨hp_r, _, _⟩ := primePow_minFac_pow hq
      set M := layerStepAmpExp e
      have hM_pos : 1 ≤ M := by unfold M layerStepAmpExp; omega
      set B₀ := layerStepNormB0 s q e K
      set R_mod := q.minFac ^ M
      set ℓ_step := layerStepScale s q e K
      set e' := layerNextErr s q e K
      set K' := layerNextArity q e K
      set ℓ' := conjScaleAux s C.layerMod r (Nat.le_of_succ_le hr) e' K'
      set Q_step := layerStepPoly C r hr e K I
      have hℓ_ge : e + 2 ≤ ℓ_step + ℓ' := by
        have h1 : e + 2 ≤ ℓ_step := by
          unfold ℓ_step layerStepScale
          exact le_baseLiftScale (e + 2) B₀ R_mod
        omega
      refine ⟨by simp only [conjScaleAux]; change e ≤ ℓ_step + ℓ'; omega, fun a => ?_⟩
      -- Step A: `Q_step` approximates `decide (∀ g ∈ I, C.evalNode a g = true)` at `e + 2`.
      set I_top := I.filter fun g => C.layer g = r + 2
      set I_low := I.filter fun g => C.layer g ≤ r + 1
      let T₀ : MvPolynomial G ℤ :=
        (∏ u ∈ I_low, MvPolynomial.X u) *
          Polynomial.sumCoeffsBelow M
            (∏ g ∈ I_top, catalanFactor M (1 - finsetPrimePowIndicator q (C.wires g)))
      have hT₀_norm : polyNorm1 T₀ ≤ B₀ := by
        refine (polyNorm1_mul_le _ _).trans ?_
        have hlow_norm : polyNorm1 (∏ u ∈ I_low, (MvPolynomial.X u : MvPolynomial G ℤ)) ≤ 1 :=
          (polyNorm1_prod_le _ _).trans (by simp)
        have hz_norm : ∀ g ∈ I_top,
            polyNorm1 (1 - finsetPrimePowIndicator q (C.wires g)) ≤ (s + 2) ^ q :=
          fun g _ => polyNorm1_one_sub_finsetPrimePowIndicator_le hq (card_le_univ _)
        have htop_card : #I_top ≤ K := (card_le_card (filter_subset _ I)).trans hI_card
        have htop_norm := polyNorm1_sumCoeffsBelow_prod_catalanFactor_le I_top M K ((s + 2) ^ q)
          (Nat.one_le_pow _ _ (by omega)) htop_card hz_norm
        calc _ ≤ 1 * B₀ := Nat.mul_le_mul hlow_norm htop_norm
          _ = B₀ := one_mul B₀
      have hR_bound : 4 * 2 ^ (2 * (e + 2)) ≤ R_mod := by
        have h1 : 4 * 2 ^ (2 * (e + 2)) ≤ 2 ^ M := by
          have : 4 * 2 ^ (2 * (e + 2)) = 2 ^ (2 * (e + 2) + 2) := by
            rw [add_comm _ 2, pow_add]; ring
          rw [this]
          exact Nat.pow_le_pow_right (by decide)
            (by change 2 * (e + 2) + 2 ≤ 2 * (e + 2) + 3; omega)
        exact h1.trans (Nat.pow_le_pow_left hp_r.two_le M)
      let v : G → Bool := C.evalNode a
      let bI : Bool := decide (∀ g ∈ I, C.evalNode a g = true)
      have hT₀_mod : MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) T₀ ≡
          Cslib.BitString.bitVal ℤ bI [ZMOD (R_mod : ℤ)] := by
        simp only [T₀, MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X]
        have hlow_eq : (∏ u ∈ I_low, Cslib.BitString.bitVal ℤ (v u)) =
            Cslib.BitString.bitVal ℤ (decide (∀ u ∈ I_low, v u = true)) := by
          by_cases hlow : ∀ u ∈ I_low, v u = true
          · rw [decide_eq_true hlow, Cslib.BitString.bitVal_true]
            exact prod_eq_one fun u hu => by simp [hlow u hu]
          · rw [decide_eq_false hlow, Cslib.BitString.bitVal_false]
            push Not at hlow
            obtain ⟨u, hu, hvu⟩ := hlow
            exact prod_eq_zero hu (by simp [Bool.eq_false_iff.2 hvu])
        have hz_mod : ∀ g ∈ I_top,
            MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u))
              (1 - finsetPrimePowIndicator q (C.wires g)) ≡
              (if v g then 0 else 1) [ZMOD (q.minFac : ℤ)] := by
          intro g hg
          have hgl : C.layer g = r + 2 := (mem_filter.1 hg).2
          have hg_eval : v g =
              decide (#((C.wires g).filter fun u => v u = true) % q = 0) := by
            simpa [v, hgl, q] using C.evalNode_layer_ge_two a (g := g) (by omega)
          have hcong := eval_finsetPrimePowIndicator_modEq hq (C.wires g) v
          rw [← hg_eval] at hcong
          rw [map_sub, map_one]
          have hsub := Int.ModEq.sub_left 1 hcong
          cases hvg : v g <;> simpa [hvg, Cslib.BitString.bitVal] using hsub
        let evRing : MvPolynomial G ℤ →+* ℤ :=
          MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u))
        have heval_sum : evRing (Polynomial.sumCoeffsBelow M
            (∏ g ∈ I_top, catalanFactor M (1 - finsetPrimePowIndicator q (C.wires g)))) =
            Polynomial.sumCoeffsBelow M
              (∏ g ∈ I_top, catalanFactor M
                (evRing (1 - finsetPrimePowIndicator q (C.wires g)))) := by
          simp only [Polynomial.sumCoeffsBelow, map_sum, ← Polynomial.coeff_map,
            Polynomial.map_prod]
          refine Finset.sum_congr rfl fun s _ =>
            congr_arg (fun P : Polynomial ℤ => P.coeff s) (prod_congr rfl fun g _ => ?_)
          ext t
          rw [Polynomial.coeff_map, coeff_catalanFactor, coeff_catalanFactor]
          split_ifs
          · rw [map_mul, map_pow, map_sub, map_pow]
            congr 1
            simp only [Polynomial.evalInt]
            rw [Polynomial.hom_eval₂ (catalanDigit t) (Int.castRingHom _) evRing _,
              show evRing.comp (Int.castRingHom _) = Int.castRingHom _ by ext m; simp]
          · simp
        change _ * evRing _ ≡ _ [ZMOD _]
        rw [hlow_eq, heval_sum]
        have htop_mod := sumCoeffsBelow_prod_catalanFactor_modEq I_top hM_pos (q.minFac : ℤ)
          (fun g => evRing (1 - finsetPrimePowIndicator q (C.wires g))) v hz_mod
        refine (Int.ModEq.mul_left _ htop_mod).trans ?_
        have hb_split : bI = (decide (∀ u ∈ I_low, v u = true) &&
            decide (∀ i ∈ I_top, v i = true)) := by
          dsimp only [bI]
          rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
            decide_eq_true_eq]
          simp only [v, I_low, I_top, mem_filter]
          refine ⟨fun hall => ⟨fun u hu => hall u hu.1, fun g hg => hall g hg.1⟩,
            fun ⟨h1, h2⟩ g hg => ?_⟩
          have hl := hI_layer g hg
          by_cases htop : C.layer g = r + 2
          · exact h2 g ⟨hg, htop⟩
          · exact h1 g ⟨hg, by omega⟩
        have hmul (x y : Bool) :
            Cslib.BitString.bitVal ℤ x * Cslib.BitString.bitVal ℤ y =
              Cslib.BitString.bitVal ℤ (x && y) := by
          cases x <;> cases y <;> rfl
        suffices heq : ∀ d : Decidable (∀ i ∈ I_top, v i = true),
            Cslib.BitString.bitVal ℤ (decide (∀ u ∈ I_low, v u = true)) *
              Cslib.BitString.bitVal ℤ (@decide (∀ i ∈ I_top, v i = true) d) =
            Cslib.BitString.bitVal ℤ bI by
          rw [heq]
        intro d
        rw [hmul, hb_split]
        exact congr_arg (fun x => Cslib.BitString.bitVal ℤ
          (decide (∀ u ∈ I_low, v u = true) && x)) ((@decide_eq_decide _ _ d _).2 Iff.rfl)
      obtain ⟨_, E_step, hE_step0, hE_step_le, hQ_step_mod⟩ :=
        eval_baseLiftPoly_spec (p := 2) (R_mod := R_mod) (e := e + 2) (B₀ := B₀)
          le_rfl (by omega) hR_bound hT₀_norm v bI hT₀_mod
      -- Step B: expand `eval v Q_step` over `d ∈ Q_step.support` and substitute lower
      -- `conjPolyAux`.
      have hQ_step_eval : MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) Q_step =
          ∑ d ∈ Q_step.support, Q_step.coeff d *
            Cslib.BitString.bitVal ℤ (decide (∀ u ∈ d.support, C.evalNode a u = true)) := by
        conv_lhs => rw [Q_step.as_sum, MvPolynomial.eval_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.eval_monomial]
        congr 1
        rw [Finsupp.prod]
        have hprod_eq : (∏ u ∈ d.support, Cslib.BitString.bitVal ℤ (v u) ^ d u) =
            ∏ u ∈ d.support, Cslib.BitString.bitVal ℤ (v u) :=
          prod_congr rfl fun u hu => Cslib.BitString.bitVal_pow (v u)
            (Finsupp.mem_support_iff.1 hu)
        rw [hprod_eq]
        by_cases hall : ∀ u ∈ d.support, v u = true
        · rw [decide_eq_true hall, Cslib.BitString.bitVal_true]
          exact prod_eq_one fun u hu => by simp [hall u hu]
        · rw [decide_eq_false hall, Cslib.BitString.bitVal_false]
          push Not at hall
          obtain ⟨u, hu, hvu⟩ := hall
          exact prod_eq_zero hu (by simp [Bool.eq_false_iff.2 hvu])
      have hd_ih : ∀ d ∈ Q_step.support, ∃ Ed : ℤ,
          0 ≤ Ed ∧ Ed ≤ (2 : ℤ) ^ (ℓ' - e') ∧
          MvPolynomial.eval (boolPoint ℤ a)
            (conjPolyAux C r (Nat.le_of_succ_le hr) e' K' d.support) ≡
            Cslib.BitString.bitVal ℤ (decide (∀ u ∈ d.support, C.evalNode a u = true)) *
              (2 : ℤ) ^ ℓ' + Ed [ZMOD (2 : ℤ) ^ (ℓ' + e')] := by
        intro d hd
        obtain ⟨hdc, hdl⟩ := layerStepPoly_support_props C r hr e K hI_card hd
        exact (conjPolyAux_isIntBaseApprox C r (Nat.le_of_succ_le hr)
          (layerNextErr_pos _ _ _ _) hdc hdl).2 a
      choose Ed hEd using fun d : {d // d ∈ Q_step.support} => hd_ih d.1 d.2
      set offset : ℤ := (2 : ℤ) ^ (ℓ_step + ℓ' - e - 2)
      set E_sub : ℤ := ∑ d ∈ Q_step.support.attach, Q_step.coeff d.1 * Ed d
      set E_tot : ℤ := (2 : ℤ) ^ ℓ' * E_step + E_sub + offset
      have hQ_norm : polyNorm1 Q_step ≤ layerStepL1Max s q e K :=
        polyNorm1_baseLiftPoly_le 2 R_mod (e + 2) B₀ (by decide) hT₀_norm
      have hE_sub_abs : |E_sub| ≤ offset := by
        have h1 : |E_sub| ≤ (polyNorm1 Q_step : ℤ) * (2 : ℤ) ^ (ℓ' - e') := by
          calc |E_sub| ≤ ∑ d ∈ Q_step.support.attach, |Q_step.coeff d.1 * Ed d| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d ∈ Q_step.support.attach, |Q_step.coeff d.1| * (2 : ℤ) ^ (ℓ' - e') :=
                Finset.sum_le_sum fun d _ => by
                  rw [abs_mul, abs_of_nonneg (hEd d).1]
                  exact mul_le_mul_of_nonneg_left (hEd d).2.1 (abs_nonneg _)
            _ = (∑ d ∈ Q_step.support, |Q_step.coeff d|) * (2 : ℤ) ^ (ℓ' - e') := by
                rw [← Finset.sum_mul, sum_attach Q_step.support fun m => |Q_step.coeff m|]
            _ = (polyNorm1 Q_step : ℤ) * (2 : ℤ) ^ (ℓ' - e') := by
                rw [← cast_polyNorm1_eq_sum_abs]
        have he'_le : e' ≤ ℓ' := le_conjScaleAux s C.layerMod r (Nat.le_of_succ_le hr) e' K'
        have hL1_pow : layerStepL1Max s q e K < 2 ^ (Nat.log 2 (layerStepL1Max s q e K + 1) + 1) :=
          (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide) _)
        have hexp_le : (Nat.log 2 (layerStepL1Max s q e K + 1) + 1) + (ℓ' - e') ≤
            ℓ_step + ℓ' - e - 2 := by
          have he'eq : e' = ℓ_step + e + 3 + Nat.log 2 (layerStepL1Max s q e K + 1) := rfl
          omega
        calc |E_sub| ≤ (layerStepL1Max s q e K : ℤ) * (2 : ℤ) ^ (ℓ' - e') :=
              h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ_norm) (by positivity))
          _ ≤ (2 : ℤ) ^ (Nat.log 2 (layerStepL1Max s q e K + 1) + 1) * (2 : ℤ) ^ (ℓ' - e') :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hL1_pow.le) (by positivity)
          _ = (2 : ℤ) ^ ((Nat.log 2 (layerStepL1Max s q e K + 1) + 1) + (ℓ' - e')) :=
              (pow_add _ _ _).symm
          _ ≤ offset := pow_le_pow_right₀ (by norm_num) hexp_le
      have hstep_scaled : (2 : ℤ) ^ ℓ' * E_step ≤ offset := by
        have hℓ_step_ge : e + 2 ≤ ℓ_step := by
          unfold ℓ_step layerStepScale
          exact le_baseLiftScale (e + 2) B₀ R_mod
        calc (2 : ℤ) ^ ℓ' * E_step ≤ (2 : ℤ) ^ ℓ' * (2 : ℤ) ^ (ℓ_step - (e + 2)) :=
              mul_le_mul_of_nonneg_left hE_step_le (by positivity)
          _ = (2 : ℤ) ^ (ℓ' + (ℓ_step - (e + 2))) := (pow_add _ _ _).symm
          _ = offset := by dsimp only [offset]; congr 1; omega
      have hoff4 : 4 * offset = (2 : ℤ) ^ (conjScaleAux s C.layerMod (r + 1) hr e K - e) := by
        have hc : conjScaleAux s C.layerMod (r + 1) hr e K = ℓ_step + ℓ' := rfl
        rw [hc]
        have : ℓ_step + ℓ' - e = 2 + (ℓ_step + ℓ' - e - 2) := by omega
        rw [this, pow_add]; norm_num [offset]
      have hstep0 : 0 ≤ (2 : ℤ) ^ ℓ' * E_step := mul_nonneg (by positivity) hE_step0
      have hoff0 : (0 : ℤ) ≤ offset := by positivity
      have hEtot_le : E_tot ≤ ((2 : ℕ) : ℤ) ^ (conjScaleAux s C.layerMod (r + 1) hr e K - e) := by
        dsimp only [E_tot]
        rw [Nat.cast_ofNat, ← hoff4]
        linarith [(abs_le.1 hE_sub_abs).2, hstep_scaled, hoff0]
      refine ⟨E_tot, by linarith [(abs_le.1 hE_sub_abs).1, hstep0], hEtot_le, ?_⟩
      -- Congruence modulo `2 ^ (ℓ_step + ℓ' + e)`:
      simp only [conjPolyAux, conjScaleAux]
      change MvPolynomial.eval (boolPoint ℤ a)
          (MvPolynomial.C offset + ∑ d ∈ Q_step.support, MvPolynomial.C (Q_step.coeff d) *
            conjPolyAux C r (Nat.le_of_succ_le hr) e' K' d.support) ≡
        Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ (ℓ_step + ℓ') + E_tot
          [ZMOD (2 : ℤ) ^ ((ℓ_step + ℓ') + e)]
      rw [MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum,
        ← sum_attach Q_step.support]
      have hsum_mod : (∑ d ∈ Q_step.support.attach,
          MvPolynomial.eval (boolPoint ℤ a)
            (MvPolynomial.C (Q_step.coeff d.1) *
              conjPolyAux C r (Nat.le_of_succ_le hr) e' K' d.1.support)) ≡
          (∑ d ∈ Q_step.support.attach, Q_step.coeff d.1 *
            (Cslib.BitString.bitVal ℤ (decide (∀ u ∈ d.1.support, C.evalNode a u = true)) *
              (2 : ℤ) ^ ℓ' + Ed d)) [ZMOD (2 : ℤ) ^ ((ℓ_step + ℓ') + e)] := by
        refine Int.ModEq.sum fun d _ => ?_
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
        have hd_mod : _ ≡ _ [ZMOD (2 : ℤ) ^ ((ℓ_step + ℓ') + e)] :=
          Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (by
            have : e' = ℓ_step + e + 3 + Nat.log 2 (layerStepL1Max s q e K + 1) := rfl
            omega)) (hEd d).2.2
        exact Int.ModEq.mul_left _ hd_mod
      have hadd_mod := Int.ModEq.add_left offset hsum_mod
      refine hadd_mod.trans ?_
      have hrhs_split : offset + (∑ d ∈ Q_step.support.attach, Q_step.coeff d.1 *
          (Cslib.BitString.bitVal ℤ (decide (∀ u ∈ d.1.support, C.evalNode a u = true)) *
            (2 : ℤ) ^ ℓ' + Ed d)) =
          MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) Q_step * (2 : ℤ) ^ ℓ' +
            E_sub + offset := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, E_sub]
        rw [sum_attach Q_step.support fun m =>
          Q_step.coeff m * Cslib.BitString.bitVal ℤ
            (decide (∀ u ∈ m.support, C.evalNode a u = true)),
          ← hQ_step_eval]
        ring
      rw [hrhs_split]
      have hQ_mul : MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) Q_step *
          (2 : ℤ) ^ ℓ' ≡
          (Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ ℓ_step + E_step) * (2 : ℤ) ^ ℓ'
            [ZMOD (2 : ℤ) ^ ((ℓ_step + ℓ') + e)] := by
        have h1 : MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) Q_step ≡
            Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ ℓ_step + E_step
              [ZMOD (2 : ℤ) ^ (ℓ_step + e)] := by
          have hls : baseLiftScale (e + 2) B₀ R_mod = ℓ_step := rfl
          rw [hls, Nat.cast_ofNat] at hQ_step_mod
          exact Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) (by omega)) hQ_step_mod
        rw [Int.modEq_iff_dvd] at h1 ⊢
        obtain ⟨k, hk⟩ := h1
        refine ⟨k, ?_⟩
        calc (Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ ℓ_step + E_step) * (2 : ℤ) ^ ℓ' -
              MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) Q_step * (2 : ℤ) ^ ℓ'
            = ((Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ ℓ_step + E_step) -
                MvPolynomial.eval (fun u => Cslib.BitString.bitVal ℤ (v u)) Q_step) *
                (2 : ℤ) ^ ℓ' := by ring
          _ = (2 : ℤ) ^ (ℓ_step + e) * k * (2 : ℤ) ^ ℓ' := by rw [hk]
          _ = (2 : ℤ) ^ ((ℓ_step + ℓ') + e) * k := by
              rw [show (ℓ_step + ℓ') + e = (ℓ_step + e) + ℓ' by omega, pow_add]
              ring
      refine (Int.ModEq.add_right offset (Int.ModEq.add_right E_sub hQ_mul)).trans ?_
      have heq_final : (Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ ℓ_step + E_step) * (2 : ℤ) ^ ℓ' +
          E_sub + offset =
          Cslib.BitString.bitVal ℤ bI * (2 : ℤ) ^ (ℓ_step + ℓ') + E_tot := by
        simp only [E_tot, pow_add]
        ring
      rw [heq_final]

/-- Isomorphism equivariance of `conjScaleAux` and `conjPolyAux` (core of **Lemma 3.7**). -/
theorem conjScaleAux_iso_eq {n h : ℕ} {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {π : Equiv.Perm (Fin n)}
    {C : LayeredModularCircuit n h G} {C' : LayeredModularCircuit n h G'}
    (ρ : LayeredCircuitIso π C C') (r : ℕ) (hr : r ≤ h) (e K : ℕ) :
    conjScaleAux C.size C.layerMod r hr e K = conjScaleAux C'.size C'.layerMod r hr e K := by
  have hsize : C.size = C'.size := Fintype.card_congr ρ.equiv
  rw [hsize, ρ.layerMod_eq]

theorem conjPolyAux_map_iso {n h : ℕ} {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {π : Equiv.Perm (Fin n)}
    {C : LayeredModularCircuit n h G} {C' : LayeredModularCircuit n h G'}
    (ρ : LayeredCircuitIso π C C') :
    ∀ (r : ℕ) (hr : r ≤ h) (e K : ℕ) (I : Finset G),
      MvPolynomial.rename π (conjPolyAux C r hr e K I) =
        conjPolyAux C' r hr e K (I.map ρ.equiv.toEmbedding)
  | 0, _, e, _, I => by
      simp only [conjPolyAux, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]
      congr 1
      have hbi : (I.map ρ.equiv.toEmbedding).biUnion (bottomInputVars C') =
          (I.biUnion (bottomInputVars C)).map π.toEmbedding := by
        ext j
        simp only [mem_biUnion, mem_map, Equiv.coe_toEmbedding, bottomInputVars]
        constructor
        · rintro ⟨g', ⟨g, hg, rfl⟩, hj⟩
          rw [ρ.map_layer g] at hj
          split_ifs at hj with h0 h1
          · have hj' : C'.inputs j = ρ.equiv g := (mem_filter.1 hj).2
            refine ⟨π.symm j, ⟨g, hg, ?_⟩, π.apply_symm_apply j⟩
            rw [ite_eq_left h0, mem_filter]
            refine ⟨mem_univ _, ρ.equiv.injective ?_⟩
            rw [ρ.map_inputs, π.apply_symm_apply, hj']
          · have hj' : C'.inputs j ∈ C'.wires (ρ.equiv g) := (mem_filter.1 hj).2
            refine ⟨π.symm j, ⟨g, hg, ?_⟩, π.apply_symm_apply j⟩
            rw [ite_eq_right h0, ite_eq_left h1, mem_filter]
            refine ⟨mem_univ _, (ρ.map_wires g (C.inputs (π.symm j))).2 ?_⟩
            rwa [ρ.map_inputs, π.apply_symm_apply]
          · simp at hj
        · rintro ⟨i, ⟨g, hg, hi⟩, rfl⟩
          refine ⟨ρ.equiv g, ⟨g, hg, rfl⟩, ?_⟩
          rw [ρ.map_layer g]
          split_ifs at hi ⊢ with h0 h1
          · have hi' : C.inputs i = g := (mem_filter.1 hi).2
            exact mem_filter.2 ⟨mem_univ _, by rw [← ρ.map_inputs, hi']⟩
          · have hi' : C.inputs i ∈ C.wires g := (mem_filter.1 hi).2
            exact mem_filter.2 ⟨mem_univ _, by rw [← ρ.map_inputs]; exact (ρ.map_wires _ _).1 hi'⟩
          · simp at hi
      rw [hbi, prod_map]
      rfl
  | r + 1, hr, e, K, I => by
      have hsize : C.size = C'.size := Fintype.card_congr ρ.equiv
      have hmod_r : C.layerMod ⟨r, hr⟩ = C'.layerMod ⟨r, hr⟩ :=
        congr_fun ρ.layerMod_eq ⟨r, hr⟩
      have hscale_r := conjScaleAux_iso_eq ρ r (Nat.le_of_succ_le hr)
        (layerNextErr C.size (C.layerMod ⟨r, hr⟩) e K)
        (layerNextArity (C.layerMod ⟨r, hr⟩) e K)
      have hQ_step : MvPolynomial.rename ρ.equiv (layerStepPoly C r hr e K I) =
          layerStepPoly C' r hr e K (I.map ρ.equiv.toEmbedding) := by
        unfold layerStepPoly
        dsimp only
        rw [hsize, hmod_r, rename_baseLiftPoly, map_mul, map_prod]
        have hI_low : (I.map ρ.equiv.toEmbedding).filter (fun g' => C'.layer g' ≤ r + 1) =
            (I.filter fun g => C.layer g ≤ r + 1).map ρ.equiv.toEmbedding := by
          ext g'
          simp only [mem_filter, mem_map, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨⟨g, hg, hgg'⟩, hl⟩ => ?_, ?_⟩
          · subst hgg'
            exact ⟨g, ⟨hg, by rwa [ρ.map_layer] at hl⟩, rfl⟩
          · rintro ⟨g, ⟨hg, hl⟩, hgg'⟩
            subst hgg'
            exact ⟨⟨g, hg, rfl⟩, by rwa [ρ.map_layer]⟩
        have hI_top : (I.map ρ.equiv.toEmbedding).filter (fun g' => C'.layer g' = r + 2) =
            (I.filter fun g => C.layer g = r + 2).map ρ.equiv.toEmbedding := by
          ext g'
          simp only [mem_filter, mem_map, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨⟨g, hg, hgg'⟩, hl⟩ => ?_, ?_⟩
          · subst hgg'
            exact ⟨g, ⟨hg, by rwa [ρ.map_layer] at hl⟩, rfl⟩
          · rintro ⟨g, ⟨hg, hl⟩, hgg'⟩
            subst hgg'
            exact ⟨⟨g, hg, rfl⟩, by rwa [ρ.map_layer]⟩
        rw [hI_low, hI_top, prod_map]
        congr 2
        · exact prod_congr rfl fun u _ => MvPolynomial.rename_X ρ.equiv u
        · refine rename_sumCoeffsBelow_prod_catalanFactor ρ.equiv ρ.equiv _ _ _ _ fun g _ => ?_
          rw [map_sub, map_one, rename_finsetPrimePowIndicator]
          congr 2
          ext u'
          simp only [mem_map, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨u, hu, huu'⟩ => ?_,
            fun hu' => ⟨ρ.equiv.symm u',
              (ρ.map_wires g (ρ.equiv.symm u')).2 (by simpa using hu'),
              ρ.equiv.apply_symm_apply u'⟩⟩
          subst huu'
          exact (ρ.map_wires g u).1 hu
      simp only [conjPolyAux, map_add, MvPolynomial.rename_C, map_sum, map_mul]
      congr 1
      · congr 1
        rw [conjScaleAux_iso_eq ρ r (Nat.le_of_succ_le hr), hsize, hmod_r]
      · rw [← hQ_step]
        set Q := layerStepPoly C r hr e K I
        refine Finset.sum_nbij' (fun d => d.mapDomain ρ.equiv) (fun d' => d'.mapDomain ρ.equiv.symm)
          (fun d hd => ?_) (fun d' hd' => ?_) (fun d _ => ?_) (fun d' _ => ?_) (fun d _ => ?_)
        · rw [MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_rename_mapDomain ρ.equiv ρ.equiv.injective]
          exact MvPolynomial.mem_support_iff.1 hd
        · rw [MvPolynomial.mem_support_iff] at hd' ⊢
          have hd'_eq : d' = (d'.mapDomain ρ.equiv.symm).mapDomain ρ.equiv := by
            rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
          rw [hd'_eq, MvPolynomial.coeff_rename_mapDomain ρ.equiv ρ.equiv.injective] at hd'
          exact hd'
        · rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
        · rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
        · rw [MvPolynomial.coeff_rename_mapDomain ρ.equiv ρ.equiv.injective]
          congr 1
          rw [conjPolyAux_map_iso ρ r (Nat.le_of_succ_le hr), hsize, hmod_r]
          congr 1
          ext u'
          simp only [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply, mem_map,
            Equiv.coe_toEmbedding]
          refine ⟨?_, fun h => ⟨ρ.equiv.symm u', h, ρ.equiv.apply_symm_apply u'⟩⟩
          rintro ⟨a, ha, hau⟩
          subst hau
          simpa using ha

/-! ### 4. Exported layered circuit theorems (Lemmas 3.4, 3.3, 3.7, 3.6, Cor. 1, Lemma 5.2) -/

/-- Canonical integer scale `ℓ` for `C` at precision `e` (**Lemma 3.4**). -/
def layeredIntScale {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (e : ℕ) : ℕ :=
  conjScaleAux C.size C.layerMod h le_rfl e 1

/-- Canonical base-`2` integer polynomial encoding `C` at precision `e` (**Lemma 3.4**). -/
noncomputable def layeredIntPoly {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (e : ℕ) : MvPolynomial (Fin n) ℤ :=
  conjPolyAux C h le_rfl e 1 {C.output}

/-- **Lemma 3.4 (`\label{lem:cczintpoly}`, `main.tex:345-351`)**: `layeredIntPoly C e` (`e ≥ 1`)
encodes `C.eval` in base `2` at scale `layeredIntScale C e` with precision `e`. -/
theorem layeredIntPoly_isIntBaseApprox {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {e : ℕ} (he : 1 ≤ e) :
    IsIntBaseApprox 2 (layeredIntScale C e) e (layeredIntPoly C e) C.eval := by
  unfold layeredIntScale layeredIntPoly
  have h := conjPolyAux_isIntBaseApprox C h le_rfl (e := e) (K := 1) he
    (I := {C.output}) (by simp)
    (fun g hg => by rw [mem_singleton.1 hg]; exact C.layer_le C.output)
  convert h using 1
  funext x
  exact (C.decide_forall_singleton_output x).symm

/-- Degree bound for `layeredIntPoly C e` (**Lemma 3.4 & Lemma 5.2**):
`deg ≤ max 1 C.bottomFanIn * (∏ j, C.layerMod j) * (1 + e) * (256 * (⌊log₂(s + 4)⌋ + 2)) ^ h`. -/
theorem totalDegree_layeredIntPoly_le {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {e : ℕ} (he : 1 ≤ e) :
    (layeredIntPoly C e).totalDegree ≤
      max 1 C.bottomFanIn * (∏ j : Fin h, C.layerMod j) * (1 + e) *
        (256 * (Nat.log 2 (C.size + 4) + 2)) ^ h := by
  rw [← prodLayerModPrefix_full]
  exact totalDegree_conjPolyAux_le C h le_rfl he (I := {C.output}) (by simp)
    (fun g hg => by rw [mem_singleton.1 hg]; exact C.layer_le C.output)

/-- **Lemma 3.4 existential form (`\label{lem:cczintpoly}`, `main.tex:345-351`)**. -/
theorem layered_exists_int_poly {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {e : ℕ} (he : 1 ≤ e) :
    ∃ (Q : MvPolynomial (Fin n) ℤ) (ℓ : ℕ),
      Q.totalDegree ≤ max 1 C.bottomFanIn * (∏ j : Fin h, C.layerMod j) * (1 + e) *
        (256 * (Nat.log 2 (C.size + 4) + 2)) ^ h ∧
      IsIntBaseApprox 2 ℓ e Q C.eval :=
  ⟨layeredIntPoly C e, layeredIntScale C e, totalDegree_layeredIntPoly_le C he,
    layeredIntPoly_isIntBaseApprox C he⟩

/-- Precision exponent `e = max 2 (⌊log₂(20 * max 1 n)⌋ + 1)` giving `1 / 2 ^ (e + 1) ≤ 1 / (20n)`.
-/
@[expose] def layeredTorusErrExp (n : ℕ) : ℕ :=
  max 2 (Nat.log 2 (20 * max 1 n) + 1)

/-- Upper bound on `layeredTorusErrExp n` for `1 ≤ n` when `20 * n ≤ 2 ^ B`. -/
theorem layeredTorusErrExp_le_of_pow_bound {n B : ℕ} (hn : 1 ≤ n) (h20 : 20 * n ≤ 2 ^ B) :
    layeredTorusErrExp n ≤ max 2 (B + 1) := by
  unfold layeredTorusErrExp
  rw [max_eq_right hn]
  have hlog : Nat.log 2 (20 * n) ≤ B :=
    (Nat.log_mono_right h20).trans_eq (Nat.log_pow (by decide) B)
  exact max_le_max le_rfl (by omega)

/-- Canonical torus polynomial approximating `C` at precision parameter `e` (`main.tex:359`). -/
noncomputable def layeredTorusPolyAtErr {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (e : ℕ) : MvPolynomial (Fin n) ℝ :=
  scaleIntPolyToTorus 2 (layeredIntScale C e) (layeredIntPoly C e)

/-- Canonical torus polynomial approximating `C` within `1 / (20 * n)` (**Lemma 3.3**). -/
noncomputable def layeredTorusPoly {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) : MvPolynomial (Fin n) ℝ :=
  layeredTorusPolyAtErr C (layeredTorusErrExp n)

/-- **Lemma 3.3 (`\label{lem:ccztorus}`, `main.tex:335-339`)**: for `n ≥ 1`, `layeredTorusPoly C`
approximates `C.eval` within `1 / (20 * n)` error with degree `(log s)^{O(h)}`. -/
theorem layeredTorusPoly_isTorusApprox {n h : ℕ} (hn : 1 ≤ n)
    {G : Type*} [Fintype G] [DecidableEq G] (C : LayeredModularCircuit n h G) :
    IsTorusApprox (layeredTorusPoly C) C.eval (1 / (20 * (n : ℝ))) := by
  set e := layeredTorusErrExp n
  have he2 : 2 ≤ e := le_max_left 2 _
  have hbase := (layeredIntPoly_isIntBaseApprox C (by omega : 1 ≤ e)).toTorusApprox he2
  refine hbase.mono_err ?_ (one_div_twenty_mul_lt_quarter hn)
  have h20 : 20 * n < 2 ^ e := by
    calc 20 * n = 20 * max 1 n := by rw [max_eq_right hn]
      _ < 2 ^ (Nat.log 2 (20 * max 1 n) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (le_max_right 2 _)
  have hpow : (20 * (n : ℝ)) ≤ (2 : ℝ) ^ (e + 1) := by
    have hnat : 20 * n ≤ 2 ^ (e + 1) :=
      h20.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < 20 * (n : ℝ) := by positivity
  exact one_div_le_one_div_of_le hn_pos hpow

theorem totalDegree_layeredTorusPoly_le {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) :
    (layeredTorusPoly C).totalDegree ≤
      max 1 C.bottomFanIn * (∏ j : Fin h, C.layerMod j) * (1 + layeredTorusErrExp n) *
        (256 * (Nat.log 2 (C.size + 4) + 2)) ^ h :=
  (totalDegree_scaleIntPolyToTorus_le 2 _ _).trans
    (totalDegree_layeredIntPoly_le C (by unfold layeredTorusErrExp; omega))

/-- **Lemma 3.3 existential form (`\label{lem:ccztorus}`, `main.tex:335-339`)**. -/
theorem layered_exists_torus_approx {n h : ℕ} (hn : 1 ≤ n)
    {G : Type*} [Fintype G] [DecidableEq G] (C : LayeredModularCircuit n h G) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ max 1 C.bottomFanIn * (∏ j : Fin h, C.layerMod j) *
        (1 + layeredTorusErrExp n) * (256 * (Nat.log 2 (C.size + 4) + 2)) ^ h ∧
      IsTorusApprox P C.eval (1 / (20 * (n : ℝ))) :=
  ⟨layeredTorusPoly C, totalDegree_layeredTorusPoly_le C, layeredTorusPoly_isTorusApprox hn C⟩

/-- **Lemma 3.7 (`\label{lem:permtorus}`, `main.tex:442-448`)** on `layeredIntPoly` and
`layeredTorusPolyAtErr` / `layeredTorusPoly`: isomorphic layered circuits produce syntactically
matching torus polynomials under input relabeling `π`. -/
theorem layeredIntPoly_map_iso {n h : ℕ} {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {π : Equiv.Perm (Fin n)}
    {C : LayeredModularCircuit n h G} {C' : LayeredModularCircuit n h G'}
    (ρ : LayeredCircuitIso π C C') (e : ℕ) :
    MvPolynomial.rename π (layeredIntPoly C e) = layeredIntPoly C' e := by
  unfold layeredIntPoly
  rw [conjPolyAux_map_iso ρ h le_rfl e 1 {C.output}]
  simp [ρ.map_output]

theorem layeredTorusPolyAtErr_map_iso {n h : ℕ} {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {π : Equiv.Perm (Fin n)}
    {C : LayeredModularCircuit n h G} {C' : LayeredModularCircuit n h G'}
    (ρ : LayeredCircuitIso π C C') (e : ℕ) :
    MvPolynomial.rename π (layeredTorusPolyAtErr C e) = layeredTorusPolyAtErr C' e := by
  unfold layeredTorusPolyAtErr
  have hscale : layeredIntScale C e = layeredIntScale C' e :=
    conjScaleAux_iso_eq ρ h le_rfl e 1
  rw [rename_scaleIntPolyToTorus, layeredIntPoly_map_iso ρ e, hscale]

theorem layeredTorusPoly_map_iso {n h : ℕ} {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {π : Equiv.Perm (Fin n)}
    {C : LayeredModularCircuit n h G} {C' : LayeredModularCircuit n h G'}
    (ρ : LayeredCircuitIso π C C') :
    MvPolynomial.rename π (layeredTorusPoly C) = layeredTorusPoly C' :=
  layeredTorusPolyAtErr_map_iso ρ (layeredTorusErrExp n)

/-- **Lemma 3.6 (`\label{lem:symtorus}`, `main.tex:427-430`)**: for any `Γ`-symmetric layered
modular circuit `C`, `layeredTorusPolyAtErr C e` and `layeredTorusPoly C` are `Γ`-symmetric. -/
theorem layeredTorusPolyAtErr_isGroupSymmetric {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {Γ : Subgroup (Equiv.Perm (Fin n))} (C : LayeredModularCircuit n h G)
    (hC : C.IsGroupSymmetric Γ) (e : ℕ) :
    IsGroupSymmetricPoly Γ (layeredTorusPolyAtErr C e) := by
  intro π hπ
  obtain ⟨ρ⟩ := hC π hπ
  exact layeredTorusPolyAtErr_map_iso ρ e

theorem layeredTorusPoly_isGroupSymmetric {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    {Γ : Subgroup (Equiv.Perm (Fin n))} (C : LayeredModularCircuit n h G)
    (hC : C.IsGroupSymmetric Γ) :
    IsGroupSymmetricPoly Γ (layeredTorusPoly C) :=
  layeredTorusPolyAtErr_isGroupSymmetric C hC (layeredTorusErrExp n)

/-- **Corollary 1 (`\label{corr:symtorus}`, `main.tex:432-435`)**: for any symmetric layered
modular circuit `C`, `layeredTorusPoly C` is symmetric. -/
theorem layeredTorusPoly_isSymmetric {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) (hC : C.IsSymmetric) :
    (layeredTorusPoly C).IsSymmetric :=
  (isGroupSymmetricPoly_top_iff _).1 (layeredTorusPoly_isGroupSymmetric C hC)

/-- **Lemma 5.2 (`\label{lem:modmtorus}`, `main.tex:588-592`)**: for any layered modular circuit
`C` and error exponent `e ≥ 3` (`2 ^ (-e) ≤ 1 / 8 < 1 / 4`), `layeredTorusPolyAtErr C e`
approximates `C.eval` within `2 ^ (-e)` error with degree
`≤ max 1 C.bottomFanIn * (∏ i, C.layerMod i) * (1 + e) * (256 * (⌊log₂(C.size + 4)⌋ + 2)) ^ h`
(preserving any `Γ`-symmetry of `C`). -/
theorem layered_linear_size_torus_approx {n h : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (C : LayeredModularCircuit n h G) {e : ℕ} (he : 3 ≤ e) :
    (layeredTorusPolyAtErr C e).totalDegree ≤
      max 1 C.bottomFanIn * (∏ j : Fin h, C.layerMod j) * (1 + e) *
        (256 * (Nat.log 2 (C.size + 4) + 2)) ^ h ∧
    IsTorusApprox (layeredTorusPolyAtErr C e) C.eval (1 / ((2 : ℝ) ^ e)) := by
  refine ⟨(totalDegree_scaleIntPolyToTorus_le 2 _ _).trans
    (totalDegree_layeredIntPoly_le C (by omega)), ?_⟩
  have hbase := (layeredIntPoly_isIntBaseApprox C (by omega : 1 ≤ e)).toTorusApprox (by omega)
  have herr_lt : (1 : ℝ) / ((2 : ℝ) ^ e) < 1 / 4 := by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ e := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ e := pow_le_pow_right₀ (by norm_num) he
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have herr_le : (1 : ℝ) / ((2 : ℝ) ^ (e + 1)) ≤ 1 / ((2 : ℝ) ^ e) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact hbase.mono_err herr_le herr_lt

end Papers.arxiv_2607_10236
