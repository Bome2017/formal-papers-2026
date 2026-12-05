module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jędrzej Stempin, Santiago Llorens, Felix
   Huber, "Counterexamples to the fractional coloring conjecture for triply efficient shadow
   tomography", arXiv:2608.20113, https://arxiv.org/abs/2608.20113. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.LovaszTheta
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_20113.AnticommRealization
public import Papers.arxiv_2608_20113.GraphInvariants
public import Papers.arxiv_2608_20113.PauliStrings
public import Papers.arxiv_2608_20113.RealizationIndependence

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties of the `β`-Number

This module proves unconditionally under standard Lean axioms the structural properties of the
`β`-number (commutativity index) used in Sections 4 and 6 of `arXiv:2608.20113`:

* Basic identities: `betaNumber_nonneg`, `betaNumber_of_isEmpty`, `betaNumber_of_unique`.
* **Fact (a) (`eq:chi_monotone`)**: induced-subgraph / embedding monotonicity
  `betaNumber_le_of_embedding` and isomorphism invariance `betaNumber_eq_of_iso`.
* **Fact (d) (`item:fact-d`)**: `α(G) ≤ β(G)` (`indepNum_le_betaNumber`).
* **Fact (b) (`eq:lex_product_multi`)**: exact multiplicativity under lexicographic products
  `betaNumber_lexProd` and lexicographic powers `betaNumber_lexPow`.
* **Lovász orthonormal-representation upper bound** (`betaNumber_le_of_isOrthonormalRepresentation`,
  corresponding to `β(G) ≤ ϑ(G)` in Eq. (17) / `eq:sandwich_thm`).
-/

public section

namespace Papers.arxiv_2608_20113

open Matrix Finset SimpleGraph Cslib.BitString Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder RealInnerProductSpace

section BetaProperties

variable {V W : Type*}

/-- `0 ≤ betaNumber G` for every finite simple graph `G`. -/
theorem betaNumber_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ betaNumber G := by
  obtain ⟨ρ, _, hEq⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber
    (canonicalPauliRealization G)
  rw [← hEq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For an empty graph, `betaNumber G = 0`. -/
theorem betaNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) : betaNumber G = 0 := by
  obtain ⟨_, _, hEq⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber
    (canonicalPauliRealization G)
  simpa using hEq.symm

/-- For a single-vertex graph, `betaNumber G = 1`. -/
theorem betaNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) : betaNumber G = 1 := by
  let f : G ↪g pauliAnticommGraph 0 := {
    toFun := fun _ ↦ PauliLabel.id 0
    inj' := fun _ _ _ ↦ Subsingleton.elim _ _
    map_rel_iff' := fun {u v} ↦ by
      have : u = v := Subsingleton.elim u v
      subst this
      rw [pauliAnticommGraph_adj_iff, PauliLabel.symp_self]
      simp
  }
  obtain ⟨ρ, hρ, hEq⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber f
  rw [← hEq, Fintype.sum_unique]
  change pauliExpect ρ (PauliLabel.id 0) ^ 2 = 1
  rw [pauliExpect_id hρ, one_pow]

/-- **Fact (a) for `β` (`eq:chi_monotone`)**: monotonicity of `betaNumber` under graph embeddings
(in particular, induced subgraphs). -/
theorem betaNumber_le_of_embedding [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (emb : H ↪g G) :
    betaNumber H ≤ betaNumber G := by
  classical
  let fG := canonicalPauliRealization G
  let fH : H ↪g pauliAnticommGraph (Fintype.card V) := emb.trans fG
  obtain ⟨ρ, hρ, hEq⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber fH
  rw [← hEq]
  calc ∑ w : W, pauliExpect ρ (fH w) ^ 2
      = ∑ v ∈ Finset.univ.image emb, pauliExpect ρ (fG v) ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ emb.injective h)]
          rfl
    _ ≤ ∑ v : V, pauliExpect ρ (fG v) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ ≤ betaNumber G := sum_pauliExpect_sq_le_betaNumber fG hρ

/-- Graph isomorphism invariance of `betaNumber`. -/
theorem betaNumber_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    betaNumber G = betaNumber H :=
  le_antisymm (betaNumber_le_of_embedding e.toEmbedding)
    (betaNumber_le_of_embedding e.symm.toEmbedding)

/-- **Fact (d) (`item:fact-d`)**: for every finite simple graph `G`, `α(G) ≤ β(G)`. -/
theorem indepNum_le_betaNumber [Fintype V] (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ betaNumber G := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let G_I : SimpleGraph I := G.induce (I : Set V)
  let emb : G_I ↪g G := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_rel_iff' := Iff.rfl
  }
  let eI : I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let fI : G_I ↪g pauliAnticommGraph I.card := {
    toFun := fun x ↦ ⟨0, fun k ↦ decide (k = eI x)⟩
    inj' := fun x y hEq ↦ by
      have hz := congrFun (congrArg PauliLabel.z hEq) (eI x)
      simp only [decide_true] at hz
      exact eI.injective (of_decide_eq_true hz.symm)
    map_rel_iff' := fun {x y} ↦ by
      have hnot : ¬ G_I.Adj x y :=
        fun hadj ↦ hI.isIndepSet x.2 y.2 (Subtype.coe_ne_coe.mpr hadj.ne) hadj
      rw [pauliAnticommGraph_adj_iff, PauliLabel.symp_of_x_eq_zero rfl rfl]
      simp [hnot]
  }
  let ψ0 : EuclideanSpace ℂ (Fin I.card → Bool) := WithLp.toLp 2 fun b ↦ if b = 0 then 1 else 0
  have hψ0 : ‖ψ0‖ = 1 := by
    have hsq : ‖ψ0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (0 : Fin I.card → Bool)]
      · simp [ψ0]
      · intro b _ hb; simp [ψ0, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg ψ0]
  have hdm : IsDensityMatrix (pureState ψ0) := isDensityMatrix_pureState hψ0
  have hexp (x : I) : pauliExpect (pureState ψ0) (fI x) = 1 := by
    have hre := congrArg Complex.re
      (trace_mul_pauliMatrix_eq_ofReal hdm.posSemidef.isHermitian (fI x))
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    have hy0 : (fI x).yCount = 0 := PauliLabel.yCount_of_x_eq_zero rfl
    have hx0 : (fI x).x = 0 := rfl
    have htr : (pureState ψ0 * pauliMatrix (fI x)).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        pauliMatrix_apply, hy0, pow_zero, one_mul, hx0, add_zero, ψ0]
      rw [Finset.sum_eq_single (0 : Fin I.card → Bool)]
      · rw [Finset.sum_eq_single (0 : Fin I.card → Bool)]
        · simp [show (0 : Bool) = false from rfl, signVal_false]
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr, Complex.one_re]
  calc (G.indepNum : ℝ)
      = (I.card : ℝ) := by rw [hI.card_eq]
    _ = ∑ x : I, pauliExpect (pureState ψ0) (fI x) ^ 2 := by
          simp [hexp]
    _ ≤ betaNumber G_I := sum_pauliExpect_sq_le_betaNumber fI hdm
    _ ≤ betaNumber G := betaNumber_le_of_embedding emb

/-- **Fact (b) for `β` (`eq:lex_product_multi`)**: exact multiplicativity of the `β`-number under
lexicographic graph products: `β(G [H]) = β(G) · β(H)`. -/
theorem betaNumber_lexProd [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    betaNumber (lexProd G H) = betaNumber G * betaNumber H := by
  classical
  by_cases hV : IsEmpty V
  · have : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inl hV)
    rw [betaNumber_of_isEmpty, betaNumber_of_isEmpty, zero_mul]
  by_cases hW : IsEmpty W
  · have : IsEmpty (V × W) := isEmpty_prod.mpr (Or.inr hW)
    rw [betaNumber_of_isEmpty (lexProd G H), betaNumber_of_isEmpty H, mul_zero]
  rw [not_isEmpty_iff] at hV hW
  let T := canonicalPauliRealization G
  let R := canonicalPauliRealization H
  let n₁ := Fintype.card V
  let n₂ := Fintype.card W
  let TR := lexRealization T R
  apply le_antisymm
  · -- Upper bound: `β(G [H]) ≤ β(G) * β(H)` via Hermitian diagonalization + Cauchy–Schwarz
    let κ₁ := Fin n₁ → Bool
    let κ₂ := Fin n₂ → Bool
    let B : V × W → Matrix (κ₁ × (V → κ₂)) (κ₁ × (V → κ₂)) ℂ := fun p ↦
      pauliMatrix (T p.1) ⊗ₖ Matrix.of fun y z ↦
        ∏ i : V, if i = p.1 then pauliMatrix (R p.2) (y i) (z i)
          else (1 : Matrix κ₂ κ₂ ℂ) (y i) (z i)
    have hprod_ite (y z : V → κ₂) :
        (∏ k : V, if y k = z k then (1 : ℂ) else 0) = if y = z then 1 else 0 := by
      by_cases hyz : y = z
      · subst hyz; simp
      · rw [ite_eq_right hyz]
        obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hyz
        exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
    have hneg_l (X : Matrix κ₁ κ₁ ℂ) (Y : Matrix (V → κ₂) (V → κ₂) ℂ) :
        (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [kroneckerMap_apply]
    have hneg_r (X : Matrix κ₁ κ₁ ℂ) (Y : Matrix (V → κ₂) (V → κ₂) ℂ) :
        X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [kroneckerMap_apply]
    have hslot_herm (i : V) (j : W) :
        (Matrix.of fun y z : V → κ₂ ↦
          ∏ k : V, if k = i then pauliMatrix (R j) (y k) (z k)
            else (1 : Matrix κ₂ κ₂ ℂ) (y k) (z k)).IsHermitian := by
      ext y z
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        have hh := congrFun (congrFun (pauliMatrix_isHermitian (R j)).eq (y k)) (z k)
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using hh
      · simp [hki, Matrix.one_apply, eq_comm, apply_ite]
    have hslot_mul (i₁ i₂ : V) (j₁ j₂ : W) :
        (Matrix.of fun y z : V → κ₂ ↦
          ∏ k : V, if k = i₁ then pauliMatrix (R j₁) (y k) (z k)
            else (1 : Matrix κ₂ κ₂ ℂ) (y k) (z k)) *
        (Matrix.of fun y z : V → κ₂ ↦
          ∏ k : V, if k = i₂ then pauliMatrix (R j₂) (y k) (z k)
            else (1 : Matrix κ₂ κ₂ ℂ) (y k) (z k)) =
        Matrix.of fun y z : V → κ₂ ↦
          ∏ k : V, ((if k = i₁ then pauliMatrix (R j₁) else 1) *
            (if k = i₂ then pauliMatrix (R j₂) else 1)) (y k) (z k) := by
      ext y z
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> rfl
    have hB : IsAnticommRealization (lexProd G H) B := {
      isHermitian := fun ⟨i, j⟩ ↦ by
        dsimp only [B]
        rw [IsHermitian, conjTranspose_kronecker, (pauliMatrix_isHermitian (T i)).eq,
          (hslot_herm i j).eq]
      mul_self := fun ⟨i, j⟩ ↦ by
        dsimp only [B]
        rw [← Matrix.mul_kronecker_mul, pauliMatrix_mul_self, hslot_mul]
        have h1 : (Matrix.of fun y z : V → κ₂ ↦
            ∏ k : V, ((if k = i then pauliMatrix (R j) else 1) *
              (if k = i then pauliMatrix (R j) else 1)) (y k) (z k)) = 1 := by
          ext y z
          simp only [Matrix.of_apply, Matrix.one_apply]
          have hfac (k : V) :
              ((if k = i then pauliMatrix (R j) else 1) *
                (if k = i then pauliMatrix (R j) else 1)) (y k) (z k) =
              if y k = z k then 1 else 0 := by
            by_cases hki : k = i
            · simp only [hki, ↓reduceIte, pauliMatrix_mul_self, Matrix.one_apply]
            · simp only [hki, ↓reduceIte, Matrix.mul_one, Matrix.one_apply]
          simp_rw [hfac]
          exact hprod_ite y z
        rw [h1, Matrix.one_kronecker_one]
      anticomm_of_adj := fun {p₁ p₂} hadj ↦ by
        rcases p₁ with ⟨i₁, j₁⟩
        rcases p₂ with ⟨i₂, j₂⟩
        rw [lexProd_adj] at hadj
        dsimp only [B]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hslot_mul, hslot_mul]
        rcases hadj with hGadj | ⟨rfl, hHadj⟩
        · have hne : i₁ ≠ i₂ := hGadj.ne
          have hTanti := (isAnticommRealization_pauliRealization T).anticomm_of_adj hGadj
          rw [hTanti, hneg_l]
          congr 2
          ext y z
          simp only [Matrix.of_apply]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk1 : k = i₁
          · subst hk1; simp [hne]
          · by_cases hk2 : k = i₂
            · subst hk2; simp [hk1]
            · simp [hk1, hk2]
        · have hRanti := (isAnticommRealization_pauliRealization R).anticomm_of_adj hHadj
          rw [← hneg_r]
          congr 1
          ext y z
          simp only [Matrix.of_apply, Matrix.neg_apply]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₁)]
          have hfac_i : (pauliMatrix (R j₁) * pauliMatrix (R j₂)) (y i₁) (z i₁) =
              -((pauliMatrix (R j₂) * pauliMatrix (R j₁)) (y i₁) (z i₁)) := by
            simpa [Matrix.neg_apply] using congrFun (congrFun hRanti (y i₁)) (z i₁)
          simp only [↓reduceIte, hfac_i, neg_mul]
          congr 2
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          simp [(Finset.mem_erase.mp hk).1]
      comm_of_not_adj := fun {p₁ p₂} hnot ↦ by
        rcases p₁ with ⟨i₁, j₁⟩
        rcases p₂ with ⟨i₂, j₂⟩
        rw [lexProd_adj, not_or] at hnot
        dsimp only [B]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hslot_mul, hslot_mul]
        by_cases hi : i₁ = i₂
        · subst hi
          have hnotH : ¬ H.Adj j₁ j₂ := fun hH ↦ hnot.2 ⟨rfl, hH⟩
          have hRcomm := (isAnticommRealization_pauliRealization R).comm_of_not_adj hnotH
          congr 1
          ext y z
          simp only [Matrix.of_apply]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk : k = i₁
          · subst hk
            simp only [↓reduceIte, hRcomm]
          · simp [hk]
        · have hTcomm := (isAnticommRealization_pauliRealization T).comm_of_not_adj hnot.1
          rw [hTcomm]
          congr 1
          ext y z
          simp only [Matrix.of_apply]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          by_cases hk1 : k = i₁
          · subst hk1; simp [hi]
          · by_cases hk2 : k = i₂
            · subst hk2; simp [hk1]
            · simp [hk1, hk2]
    }
    rw [← betaOfRealization_eq_betaNumber hB]
    refine betaOfRealization_le B fun ρ hρ ↦ ?_
    let c (i : V) (j : W) : ℝ := ((ρ * B (i, j)).trace).re
    let s (i : V) : ℝ := Real.sqrt (∑ j : W, c i j ^ 2)
    let S : ℝ := ∑ i : V, s i ^ 2
    have hS_eq : S = ∑ p : V × W, ((ρ * B p).trace).re ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    rw [← hS_eq]
    by_cases hS0 : S = 0
    · rw [hS0]
      exact mul_nonneg (betaNumber_nonneg G) (betaNumber_nonneg H)
    have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hS0)
    let M (i : V) : Matrix κ₂ κ₂ ℂ := ∑ j : W, (c i j : ℂ) • pauliMatrix (R j)
    have hM_herm (i : V) : (M i).IsHermitian := by
      dsimp only [M]
      rw [IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conjTranspose_smul, (pauliMatrix_isHermitian (R j)).eq, Complex.star_def,
        Complex.conj_ofReal]
    have heig_bound (i : V) (k : κ₂) :
        |(hM_herm i).eigenvalues k| ≤ s i * Real.sqrt (betaNumber H) := by
      let ψ : EuclideanSpace ℂ κ₂ := (hM_herm i).eigenvectorBasis k
      have hψ_norm : ‖ψ‖ = 1 := (hM_herm i).eigenvectorBasis.orthonormal.1 k
      have hψ_dm : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ_norm
      have heig_tr : (hM_herm i).eigenvalues k = ((pureState ψ * M i).trace).re := by
        rw [(hM_herm i).eigenvalues_eq k]
        change Complex.re _ = Complex.re _
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
          dotProduct, Pi.star_apply, Matrix.mulVec]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have htr_expand : ((pureState ψ * M i).trace).re =
          ∑ j : W, c i j * pauliExpect (pureState ψ) (R j) := by
        simp only [M, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          trace_mul_pauliMatrix_eq_ofReal hψ_dm.posSemidef.isHermitian (R j), Complex.ofReal_re]
      rw [heig_tr, htr_expand]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : W ↦ c i j)
        (fun j : W ↦ pauliExpect (pureState ψ) (R j))
      have hβH : ∑ j : W, pauliExpect (pureState ψ) (R j) ^ 2 ≤ betaNumber H :=
        sum_pauliExpect_sq_le_betaNumber R hψ_dm
      have hsq_le : (∑ j : W, c i j * pauliExpect (pureState ψ) (R j)) ^ 2 ≤
          (s i * Real.sqrt (betaNumber H)) ^ 2 := by
        calc (∑ j : W, c i j * pauliExpect (pureState ψ) (R j)) ^ 2
            ≤ (∑ j : W, c i j ^ 2) * (∑ j : W, pauliExpect (pureState ψ) (R j) ^ 2) := hcs
          _ ≤ (∑ j : W, c i j ^ 2) * betaNumber H :=
              mul_le_mul_of_nonneg_left hβH (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          _ = (s i * Real.sqrt (betaNumber H)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _),
                Real.sq_sqrt (betaNumber_nonneg H)]
      exact abs_le_of_sq_le_sq hsq_le (by positivity)
    let U (i : V) : Matrix κ₂ κ₂ ℂ := ((hM_herm i).eigenvectorUnitary : Matrix κ₂ κ₂ ℂ)
    let Uall : Matrix (V → κ₂) (V → κ₂) ℂ := Matrix.of fun y z ↦ ∏ i : V, U i (y i) (z i)
    have hUall_unit : Uallᴴ * Uall = 1 := by
      ext y z
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uall, Matrix.of_apply,
        Matrix.one_apply, Complex.star_def, map_prod]
      have hfac (i : V) :
          ∑ m : κ₂, star (U i m (y i)) * U i m (z i) = if y i = z i then 1 else 0 := by
        have hu : (U i)ᴴ * U i = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp (hM_herm i).eigenvectorUnitary.2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hu (y i)) (z i)
      simp_rw [← Complex.star_def, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (i : V) (m : κ₂) ↦ star (U i m (y i)) * U i m (z i))]
      simp_rw [hfac]
      exact hprod_ite y z
    have hUall_unit' : Uall * Uallᴴ = 1 := by
      ext y z
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uall, Matrix.of_apply,
        Matrix.one_apply, Complex.star_def, map_prod]
      have hfac (i : V) :
          ∑ m : κ₂, U i (y i) m * star (U i (z i) m) = if y i = z i then 1 else 0 := by
        have hu : U i * (U i)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (hM_herm i).eigenvectorUnitary.2
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hu (y i)) (z i)
      simp_rw [← Complex.star_def, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (i : V) (m : κ₂) ↦ U i (y i) m * star (U i (z i) m))]
      simp_rw [hfac]
      exact hprod_ite y z
    let Vunit : Matrix (κ₁ × (V → κ₂)) (κ₁ × (V → κ₂)) ℂ := 1 ⊗ₖ Uall
    have hVunit' : Vunit * Vunitᴴ = 1 := by
      dsimp only [Vunit]
      rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        hUall_unit', Matrix.one_kronecker_one]
    let ρtilde : Matrix (κ₁ × (V → κ₂)) (κ₁ × (V → κ₂)) ℂ := Vunitᴴ * ρ * Vunit
    have hρtilde_dm : IsDensityMatrix ρtilde := by
      have hVct : (Vunitᴴ)ᴴ * Vunitᴴ = 1 := by
        simpa [conjTranspose_conjTranspose] using hVunit'
      simpa [ρtilde, conjTranspose_conjTranspose] using hρ.conj_isometry hVct
    let block (ω : V → κ₂) : Matrix κ₁ κ₁ ℂ :=
      ρtilde.submatrix (fun a ↦ (a, ω)) (fun a ↦ (a, ω))
    have hblock_psd (ω : V → κ₂) : (block ω).PosSemidef := hρtilde_dm.posSemidef.submatrix _
    let pW (ω : V → κ₂) : ℝ := ((block ω).trace).re
    have hpW_nonneg (ω : V → κ₂) : 0 ≤ pW ω := by
      dsimp only [pW]
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun a _ ↦ (Complex.le_def.mp (hblock_psd ω).diag_nonneg).1
    have hpW_im (ω : V → κ₂) : ((block ω).trace).im = 0 := by
      simpa using trace_mul_im_eq_zero (hblock_psd ω).isHermitian isHermitian_one
    have hpW_sum : ∑ ω : V → κ₂, pW ω = 1 := by
      have htr : ∑ ω : V → κ₂, (block ω).trace = 1 := by
        calc ∑ ω : V → κ₂, (block ω).trace
            = ρtilde.trace := by
                simp only [Matrix.trace, Matrix.diag_apply, block, Matrix.submatrix_apply,
                  Fintype.sum_prod_type]
                exact Finset.sum_comm
          _ = 1 := hρtilde_dm.trace_eq_one
      have hre := congrArg Complex.re htr
      simpa [pW, Complex.re_sum] using hre
    let slotM (i : V) : Matrix (V → κ₂) (V → κ₂) ℂ :=
      Matrix.of fun y z ↦ ∏ k : V, if k = i then M i (y k) (z k)
        else (1 : Matrix κ₂ κ₂ ℂ) (y k) (z k)
    have hS_block :
        S = ∑ ω : V → κ₂, ∑ i : V, (hM_herm i).eigenvalues (ω i) *
          ((block ω * pauliMatrix (T i)).trace).re := by
      have hS_tr :
          (S : ℂ) = ∑ i : V,
            (ρtilde * (pauliMatrix (T i) ⊗ₖ
              Matrix.diagonal (fun ω : V → κ₂ ↦ ((hM_herm i).eigenvalues (ω i) : ℂ)))).trace := by
        have hS_raw :
            (S : ℂ) = ∑ i : V, (ρ * (pauliMatrix (T i) ⊗ₖ slotM i)).trace := by
          have h1 : (S : ℂ) = ∑ i : V, ∑ j : W, ((c i j : ℂ) * (ρ * B (i, j)).trace) := by
            simp only [S, s]
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have him := trace_mul_im_eq_zero hρ.posSemidef.isHermitian (hB.isHermitian (i, j))
            have heq : (ρ * B (i, j)).trace = (c i j : ℂ) := Complex.ext rfl him
            rw [heq, sq, Complex.ofReal_mul]
          rw [h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hterm_j (j : W) :
              (c i j : ℂ) * (ρ * B (i, j)).trace = (ρ * ((c i j : ℂ) • B (i, j))).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          have hkron_sum (X : Matrix κ₁ κ₁ ℂ) (F : W → Matrix (V → κ₂) (V → κ₂) ℂ) :
              (∑ j : W, X ⊗ₖ F j) = X ⊗ₖ (∑ j : W, F j) := by
            ext ⟨a, b⟩ ⟨c', d'⟩
            simp [kroneckerMap_apply, Finset.mul_sum]
          simp_rw [hterm_j]
          rw [← Matrix.trace_sum, ← Matrix.mul_sum]
          congr 2
          simp only [B, ← Matrix.kronecker_smul]
          rw [hkron_sum]
          congr 1
          ext y z
          simp only [slotM, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, M]
          have hpull (j : W) :
              (c i j : ℂ) * (∏ k : V, if k = i then pauliMatrix (R j) (y k) (z k)
                else (1 : Matrix κ₂ κ₂ ℂ) (y k) (z k)) =
              ((c i j : ℂ) * pauliMatrix (R j) (y i) (z i)) *
                ∏ k ∈ Finset.univ.erase i, (1 : Matrix κ₂ κ₂ ℂ) (y k) (z k) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            simp only [↓reduceIte, mul_assoc]
            congr 2
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            simp [(Finset.mem_erase.mp hk).1]
          simp_rw [hpull, ← Finset.sum_mul]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          simp [(Finset.mem_erase.mp hk).1]
        rw [hS_raw]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag_i :
            Uallᴴ * slotM i * Uall =
            Matrix.diagonal (fun ω : V → κ₂ ↦ ((hM_herm i).eigenvalues (ω i) : ℂ)) := by
          have hUMU : (U i)ᴴ * M i * U i =
              Matrix.diagonal (fun k : κ₂ ↦ ((hM_herm i).eigenvalues k : ℂ)) := by
            have hspec := (hM_herm i).conjStarAlgAut_star_eigenvectorUnitary
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
              Function.comp_def] using hspec
          have hU1U (k : V) : (U k)ᴴ * (1 : Matrix κ₂ κ₂ ℂ) * U k = 1 := by
            rw [Matrix.mul_one]
            simpa [U, Matrix.star_eq_conjTranspose] using
              Matrix.mem_unitaryGroup_iff'.mp (hM_herm k).eigenvectorUnitary.2
          ext y z
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Uall, slotM, Matrix.of_apply,
            Matrix.diagonal_apply, Complex.star_def, map_prod]
          simp_rw [← Complex.star_def]
          have hinner (m : V → κ₂) :
              (∑ n : V → κ₂, (∏ k : V, star (U k (n k) (y k))) *
                ∏ k : V, if k = i then M i (n k) (m k) else (1 : Matrix κ₂ κ₂ ℂ) (n k) (m k)) =
              ∏ k : V, ((U k)ᴴ * (if k = i then M i else 1)) (y k) (m k) := by
            simp_rw [← Finset.prod_mul_distrib]
            rw [← Fintype.prod_sum (fun (k : V) (nk : κ₂) ↦
              star (U k nk (y k)) *
                (if k = i then M i nk (m k) else (1 : Matrix κ₂ κ₂ ℂ) nk (m k)))]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_congr rfl fun nk _ ↦ ?_
            by_cases hki : k = i <;> simp [hki]
          simp_rw [hinner]
          have houter :
              (∑ m : V → κ₂, (∏ k : V, ((U k)ᴴ * (if k = i then M i else 1)) (y k) (m k)) *
                ∏ k : V, U k (m k) (z k)) =
              ∏ k : V, (((U k)ᴴ * (if k = i then M i else 1)) * U k) (y k) (z k) := by
            simp_rw [← Finset.prod_mul_distrib]
            rw [← Fintype.prod_sum (fun (k : V) (mk : κ₂) ↦
              ((U k)ᴴ * (if k = i then M i else 1)) (y k) mk * U k mk (z k))]
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            simp only [Matrix.mul_apply]
          rw [houter]
          have hfac (k : V) :
              (((U k)ᴴ * (if k = i then M i else 1)) * U k) (y k) (z k) =
                if y k = z k then (if k = i then ((hM_herm i).eigenvalues (y i) : ℂ) else 1)
                else 0 := by
            by_cases hki : k = i
            · subst hki
              simp only [↓reduceIte, hUMU, Matrix.diagonal_apply]
            · simp only [ite_eq_right hki, hU1U k, Matrix.one_apply]
          simp_rw [hfac]
          by_cases hyz : y = z
          · subst hyz
            simp only [↓reduceIte, Finset.prod_ite_eq', Finset.mem_univ]
          · rw [ite_eq_right hyz]
            have hex : ∃ k : V, y k ≠ z k := Function.ne_iff.mp hyz
            obtain ⟨k₀, hk₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
        calc (ρ * (pauliMatrix (T i) ⊗ₖ slotM i)).trace
            = ((Vunit * Vunitᴴ) * ρ * (Vunit * Vunitᴴ) * (pauliMatrix (T i) ⊗ₖ slotM i)).trace := by
                rw [hVunit', Matrix.one_mul, Matrix.mul_one]
          _ = ((Vunitᴴ * ρ * Vunit) * (Vunitᴴ * (pauliMatrix (T i) ⊗ₖ slotM i) * Vunit)).trace := by
                rw [Matrix.mul_assoc Vunit, Matrix.mul_assoc Vunit, Matrix.mul_assoc Vunit,
                  Matrix.trace_mul_comm Vunit]
                simp only [Matrix.mul_assoc]
          _ = (ρtilde * (pauliMatrix (T i) ⊗ₖ
                Matrix.diagonal (fun ω : V → κ₂ ↦ ((hM_herm i).eigenvalues (ω i) : ℂ)))).trace := by
                dsimp only [ρtilde, Vunit]
                rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
                  ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hdiag_i]
      have hre := congrArg Complex.re hS_tr
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htr_diag :
          (ρtilde * (pauliMatrix (T i) ⊗ₖ
            Matrix.diagonal (fun ω : V → κ₂ ↦ ((hM_herm i).eigenvalues (ω i) : ℂ)))).trace =
          ∑ ω : V → κ₂, ((hM_herm i).eigenvalues (ω i) : ℂ) *
            (block ω * pauliMatrix (T i)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.diagonal_apply, mul_ite, mul_zero, block,
          Matrix.submatrix_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single ω]
        · simp only [↓reduceIte]; ring
        · intro ω' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr_diag, Complex.re_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ Complex.re_ofReal_mul _ _
    have hslice (ω : V → κ₂) :
        ∑ i : V, (hM_herm i).eigenvalues (ω i) * ((block ω * pauliMatrix (T i)).trace).re ≤
          pW ω * (Real.sqrt (betaNumber H) * Real.sqrt S * Real.sqrt (betaNumber G)) := by
      rcases eq_or_lt_of_le (hpW_nonneg ω) with hp0 | hpos
      · have hblk0 := posSemidef_eq_zero_of_trace_re_eq_zero (hblock_psd ω) hp0.symm
        rw [← hp0, zero_mul, hblk0]
        simp
      · let ρω : Matrix κ₁ κ₁ ℂ := ((pW ω)⁻¹ : ℂ) • block ω
        have hρω_dm : IsDensityMatrix ρω := by
          refine ⟨?_, ?_⟩
          · have hc : (0 : ℂ) ≤ ((pW ω)⁻¹ : ℂ) := by exact_mod_cast inv_nonneg.mpr hpos.le
            exact (hblock_psd ω).smul hc
          · rw [Matrix.trace_smul, smul_eq_mul,
              show (block ω).trace = (pW ω : ℂ) from Complex.ext rfl (hpW_im ω)]
            exact_mod_cast inv_mul_cancel₀ hpos.ne'
        have hblk_eq (i : V) : ((block ω * pauliMatrix (T i)).trace).re =
            pW ω * pauliExpect ρω (T i) := by
          have h1 : block ω = (pW ω : ℂ) • ρω := by
            dsimp only [ρω]
            rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_smul]
          rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
            trace_mul_pauliMatrix_eq_ofReal hρω_dm.posSemidef.isHermitian (T i), Complex.ofReal_re]
        have hβG : ∑ i : V, pauliExpect ρω (T i) ^ 2 ≤ betaNumber G :=
          sum_pauliExpect_sq_le_betaNumber T hρω_dm
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : V ↦ s i)
          (fun i : V ↦ |pauliExpect ρω (T i)|)
        have hcs_sqrt :
            ∑ i : V, s i * |pauliExpect ρω (T i)| ≤ Real.sqrt S * Real.sqrt (betaNumber G) := by
          have hsq : (∑ i : V, s i * |pauliExpect ρω (T i)|) ^ 2 ≤
              (Real.sqrt S * Real.sqrt (betaNumber G)) ^ 2 := by
            calc (∑ i : V, s i * |pauliExpect ρω (T i)|) ^ 2
                ≤ (∑ i : V, s i ^ 2) * (∑ i : V, |pauliExpect ρω (T i)| ^ 2) := hcs
              _ = S * ∑ i : V, pauliExpect ρω (T i) ^ 2 := by simp [S, sq_abs]
              _ ≤ S * betaNumber G := mul_le_mul_of_nonneg_left hβG hS_pos.le
              _ = (Real.sqrt S * Real.sqrt (betaNumber G)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hS_pos.le, Real.sq_sqrt (betaNumber_nonneg G)]
          exact le_of_sq_le_sq hsq (by positivity)
        calc ∑ i : V, (hM_herm i).eigenvalues (ω i) * ((block ω * pauliMatrix (T i)).trace).re
            = pW ω * ∑ i : V, (hM_herm i).eigenvalues (ω i) * pauliExpect ρω (T i) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hblk_eq i]; ring
          _ ≤ pW ω * ∑ i : V, (s i * Real.sqrt (betaNumber H)) * |pauliExpect ρω (T i)| := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hpos.le
                calc (hM_herm i).eigenvalues (ω i) * pauliExpect ρω (T i)
                    ≤ |(hM_herm i).eigenvalues (ω i) * pauliExpect ρω (T i)| := le_abs_self _
                  _ = |(hM_herm i).eigenvalues (ω i)| * |pauliExpect ρω (T i)| := abs_mul _ _
                  _ ≤ (s i * Real.sqrt (betaNumber H)) * |pauliExpect ρω (T i)| :=
                      mul_le_mul_of_nonneg_right (heig_bound i (ω i)) (abs_nonneg _)
          _ = pW ω * (Real.sqrt (betaNumber H) * ∑ i : V, s i * |pauliExpect ρω (T i)|) := by
                congr 1
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ pW ω * (Real.sqrt (betaNumber H) * (Real.sqrt S * Real.sqrt (betaNumber G))) := by
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcs_sqrt (Real.sqrt_nonneg _)) hpos.le
          _ = pW ω * (Real.sqrt (betaNumber H) * Real.sqrt S * Real.sqrt (betaNumber G)) := by
                ring
    have hS_le : S ≤ Real.sqrt (betaNumber H) * Real.sqrt S * Real.sqrt (betaNumber G) := by
      calc S = ∑ ω : V → κ₂, ∑ i : V, (hM_herm i).eigenvalues (ω i) *
                ((block ω * pauliMatrix (T i)).trace).re := hS_block
        _ ≤ ∑ ω : V → κ₂, pW ω * (Real.sqrt (betaNumber H) * Real.sqrt S *
              Real.sqrt (betaNumber G)) := Finset.sum_le_sum fun ω _ ↦ hslice ω
        _ = Real.sqrt (betaNumber H) * Real.sqrt S * Real.sqrt (betaNumber G) := by
              rw [← Finset.sum_mul, hpW_sum, one_mul]
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have hsqrt_le : Real.sqrt S ≤ Real.sqrt (betaNumber G) * Real.sqrt (betaNumber H) := by
      have h1 : Real.sqrt S * Real.sqrt S ≤
          (Real.sqrt (betaNumber G) * Real.sqrt (betaNumber H)) * Real.sqrt S := by
        rw [Real.mul_self_sqrt hS_pos.le]
        linarith
      exact le_of_mul_le_mul_right h1 hsqrt_pos
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS_pos.le).symm
      _ ≤ (Real.sqrt (betaNumber G) * Real.sqrt (betaNumber H)) ^ 2 :=
          pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
      _ = betaNumber G * betaNumber H := by
          rw [mul_pow, Real.sq_sqrt (betaNumber_nonneg G), Real.sq_sqrt (betaNumber_nonneg H)]
  · -- Lower bound: `β(G) * β(H) ≤ β(G [H])` via product state `ρ_G ⊗ ρ_H^{⊗ |V|}`
    obtain ⟨ρ₁, hρ₁, hEq₁⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber T
    obtain ⟨ρ₂, hρ₂, hEq₂⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber R
    let ρ := kroneckerDensity ρ₁ (kroneckerPowerDensity (Fintype.card V) ρ₂)
    have hρ : IsDensityMatrix ρ :=
      isDensityMatrix_kroneckerDensity hρ₁ (isDensityMatrix_kroneckerPowerDensity _ hρ₂)
    calc betaNumber G * betaNumber H
        = (∑ i : V, pauliExpect ρ₁ (T i) ^ 2) * (∑ j : W, pauliExpect ρ₂ (R j) ^ 2) := by
            rw [hEq₁, hEq₂]
      _ = ∑ i : V, ∑ j : W, (pauliExpect ρ₁ (T i) * pauliExpect ρ₂ (R j)) ^ 2 := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ p : V × W, pauliExpect ρ (TR p) ^ 2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pauliExpect_lexRealization T R hρ₁ hρ₂ i j]
      _ ≤ betaNumber (lexProd G H) := sum_pauliExpect_sq_le_betaNumber TR hρ

/-- Multiplicativity of `betaNumber` under `m`-fold lexicographic powers:
`β(G^{lex m}) = β(G)^m`. -/
theorem betaNumber_lexPow [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    betaNumber (lexPow G m) = betaNumber G ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, betaNumber_eq_of_iso (lexPowZeroIso G), betaNumber_of_unique]
  | succ m ih =>
    rw [pow_succ, betaNumber_eq_of_iso (lexPowSuccIso G m), betaNumber_lexProd, ih]

/-- **Lovász orthonormal-representation upper bound** (corresponding to `β(G) ≤ ϑ(G)` in Eq. (17)
/ `eq:sandwich_thm` of `arXiv:2608.20113`): for any orthonormal representation `u : V → ℝ^d` of `G`
and unit handle `c : ℝ^d` satisfying `1 ≤ t * ⟪c, u v⟫^2` for all `v`, we have `β(G) ≤ t`. -/
theorem betaNumber_le_of_isOrthonormalRepresentation [Fintype V] (G : SimpleGraph V)
    {d : ℕ} {u : V → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d)}
    (hu : G.IsOrthonormalRepresentation u) (hc : ‖c‖ = 1)
    {t : ℝ} (ht : 0 < t) (h : ∀ v : V, 1 ≤ t * ⟪c, u v⟫ ^ 2) :
    betaNumber G ≤ t := by
  classical
  let f := canonicalPauliRealization G
  let n := Fintype.card V
  obtain ⟨ρ, hρ, hEq⟩ := exists_isDensityMatrix_pauliExpect_sq_eq_betaNumber f
  rw [← hEq]
  let S : ℝ := ∑ v : V, pauliExpect ρ (f v) ^ 2
  change S ≤ t
  by_cases hS0 : S = 0
  · rw [hS0]; exact ht.le
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS0)
  have hcu_ne (v : V) : ⟪c, u v⟫ ≠ 0 := by
    intro h0
    have := h v
    rw [h0, zero_pow two_ne_zero, mul_zero] at this
    linarith
  let coeff (v : V) : ℝ := pauliExpect ρ (f v) / ⟪c, u v⟫
  let uC (v : V) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k ↦ (u v k : ℂ)
  let cC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun k ↦ (c k : ℂ)
  have hcC_norm : ‖cC‖ = 1 := by
    have h1 : ‖cC‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cC]
    rw [hc, one_pow] at h1
    nlinarith [norm_nonneg cC]
  have hdot_uc_eq (v : V) : star (cC.ofLp) ⬝ᵥ (uC v).ofLp = (⟪c, u v⟫ : ℂ) := by
    simp only [dotProduct, Pi.star_apply, cC, uC]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hdot_uu_eq (v w : V) : star (uC v).ofLp ⬝ᵥ (uC w).ofLp = (⟪u v, u w⟫ : ℂ) := by
    simp only [dotProduct, Pi.star_apply, uC]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hpc : pureState cC = Matrix.vecMulVec cC.ofLp (star cC.ofLp) := by
    ext a b
    simp [pureState_apply, Matrix.vecMulVec_apply]
  have hdot_cc : star cC.ofLp ⬝ᵥ cC.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hcC_norm]
    simp
  have hsum_kron (F : V → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      (∑ x : V, F x ⊗ₖ pureState cC) = (∑ x : V, F x) ⊗ₖ pureState cC := by
    ext ⟨a, b⟩ ⟨c', d'⟩
    simp [kroneckerMap_apply, Finset.sum_mul]
  let M : Matrix ((Fin n → Bool) × Fin d) ((Fin n → Bool) × Fin d) ℂ :=
    ∑ v : V, (coeff v : ℂ) • (pauliMatrix (f v) ⊗ₖ Matrix.vecMulVec (uC v).ofLp (star cC.ofLp))
  let ρtilde : Matrix ((Fin n → Bool) × Fin d) ((Fin n → Bool) × Fin d) ℂ :=
    ρ ⊗ₖ pureState cC
  have hρtilde_dm : IsDensityMatrix ρtilde :=
    isDensityMatrix_kronecker hρ (isDensityMatrix_pureState hcC_norm)
  have htrM : (ρtilde * M).trace = (S : ℂ) := by
    simp only [M, ρtilde, Matrix.mul_sum, Matrix.trace_sum, S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, trace_mul_pauliMatrix_eq_ofReal hρ.posSemidef.isHermitian (f v)]
    have htr2 : (pureState cC * Matrix.vecMulVec (uC v).ofLp (star cC.ofLp)).trace =
        (⟪c, u v⟫ : ℂ) := by
      rw [hpc, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul,
        hdot_uc_eq v, dotProduct_comm, hdot_cc, mul_one]
    rw [htr2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    dsimp only [coeff]
    field_simp [hcu_ne v]
  have hMtM : Mᴴ * M = (((∑ v : V, coeff v ^ 2 : ℝ) : ℂ)) •
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ pureState cC) := by
    have hterm (v w : V) :
        ((coeff v : ℂ) • (pauliMatrix (f v) ⊗ₖ
          Matrix.vecMulVec (uC v).ofLp (star cC.ofLp)))ᴴ *
        ((coeff w : ℂ) • (pauliMatrix (f w) ⊗ₖ
          Matrix.vecMulVec (uC w).ofLp (star cC.ofLp))) =
        (((coeff v * coeff w * ⟪u v, u w⟫ : ℝ) : ℂ) •
          (pauliMatrix (f v) * pauliMatrix (f w))) ⊗ₖ pureState cC := by
      rw [conjTranspose_smul, conjTranspose_kronecker, (pauliMatrix_isHermitian (f v)).eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hvmv : (Matrix.vecMulVec (uC v).ofLp (star cC.ofLp))ᴴ *
          Matrix.vecMulVec (uC w).ofLp (star cC.ofLp) =
          (⟪u v, u w⟫ : ℂ) • pureState cC := by
        have hct : (Matrix.vecMulVec (uC v).ofLp (star cC.ofLp))ᴴ =
            Matrix.vecMulVec cC.ofLp (star (uC v).ofLp) := by
          ext a b
          simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        rw [hct, Matrix.vecMulVec_mul_vecMulVec, hdot_uu_eq v w, hpc]
        ext a b
        simp [Matrix.vecMulVec_apply]
        ring
      rw [hvmv, Matrix.kronecker_smul, smul_smul, ← Matrix.smul_kronecker]
      congr 2
      push_cast; ring
    have hexpand : Mᴴ * M =
        (∑ v : V, ∑ w : V, ((coeff v * coeff w * ⟪u v, u w⟫ : ℝ) : ℂ) •
          (pauliMatrix (f v) * pauliMatrix (f w))) ⊗ₖ pureState cC := by
      dsimp only [M]
      rw [conjTranspose_sum, Matrix.sum_mul]
      simp_rw [Matrix.mul_sum, hterm, hsum_kron]
    rw [hexpand, ← Matrix.smul_kronecker]
    congr 1
    have hpair (v w : V) (hvw : v ≠ w) :
        ((coeff v * coeff w * ⟪u v, u w⟫ : ℝ) : ℂ) • (pauliMatrix (f v) * pauliMatrix (f w)) +
        ((coeff w * coeff v * ⟪u w, u v⟫ : ℝ) : ℂ) •
          (pauliMatrix (f w) * pauliMatrix (f v)) = 0 := by
      by_cases hadj : G.Adj v w
      · have hanti := (pauliAnticommGraph_adj_iff_anticommute).mp (f.map_rel_iff.mpr hadj)
        rw [hanti, smul_neg, real_inner_comm (u w) (u v), mul_comm (coeff w) (coeff v)]
        exact neg_add_cancel _
      · rw [hu.inner_eq_zero hvw hadj, hu.inner_eq_zero hvw.symm (fun h ↦ hadj h.symm)]
        simp
    have h2 : (2 : ℂ) • ∑ v : V, ∑ w : V, ((coeff v * coeff w * ⟪u v, u w⟫ : ℝ) : ℂ) •
          (pauliMatrix (f v) * pauliMatrix (f w)) =
        (2 : ℂ) • (((∑ v : V, coeff v ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) _ ℂ)) := by
      rw [two_smul]
      nth_rewrite 2 [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hinner (v : V) :
          (∑ w : V, ((coeff v * coeff w * ⟪u v, u w⟫ : ℝ) : ℂ) •
              (pauliMatrix (f v) * pauliMatrix (f w))) +
          (∑ w : V, ((coeff w * coeff v * ⟪u w, u v⟫ : ℝ) : ℂ) •
              (pauliMatrix (f w) * pauliMatrix (f v))) =
          (2 : ℂ) • ((coeff v ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) _ ℂ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single v]
        · rw [pauliMatrix_mul_self, real_inner_self_eq_norm_sq, hu.norm_eq_one v, one_pow,
            mul_one, ← sq, two_smul]
        · intro w _ hne; exact hpair v w hne.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.smul_sum, ← Finset.sum_smul, Complex.ofReal_sum]
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    exact smul_right_injective _ h2ne h2
  have htrMtM : (ρtilde * (Mᴴ * M)).trace = ((∑ v : V, coeff v ^ 2 : ℝ) : ℂ) := by
    rw [hMtM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr1 : (ρtilde * ((1 : Matrix (Fin n → Bool) _ ℂ) ⊗ₖ pureState cC)).trace = 1 := by
      dsimp only [ρtilde]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, hρ.trace_eq_one,
        one_mul]
      have hsq : pureState cC * pureState cC = pureState cC := by
        rw [hpc, Matrix.vecMulVec_mul_vecMulVec, hdot_cc, one_smul]
      rw [hsq, (isDensityMatrix_pureState hcC_norm).trace_eq_one]
    rw [htr1, mul_one]
  have hpsd_cs : 0 ≤ ((ρtilde * ((S : ℂ) • 1 - M)ᴴ * ((S : ℂ) • 1 - M)).trace).re := by
    rw [Matrix.mul_assoc]
    exact trace_mul_re_nonneg hρtilde_dm.posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self _)
  have hexpand_cs :
      (ρtilde * ((S : ℂ) • 1 - M)ᴴ * ((S : ℂ) • 1 - M)).trace =
        ((∑ v : V, coeff v ^ 2 - S ^ 2 : ℝ) : ℂ) := by
    have hM_tr_ct : (ρtilde * Mᴴ).trace = (S : ℂ) := by
      have h1 : (ρtilde * Mᴴ).trace = star (ρtilde * M).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul,
          hρtilde_dm.posSemidef.isHermitian.eq, Matrix.trace_mul_comm]
      rw [h1, htrM, Complex.star_def, Complex.conj_ofReal]
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
      hρtilde_dm.trace_eq_one, htrM, hM_tr_ct, htrMtM, smul_eq_mul]
    push_cast
    ring
  rw [hexpand_cs, Complex.ofReal_re] at hpsd_cs
  have hsum_le : ∑ v : V, coeff v ^ 2 ≤ t * S := by
    dsimp only [S, coeff]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero (hcu_ne v))]
    calc pauliExpect ρ (f v) ^ 2
        = pauliExpect ρ (f v) ^ 2 * 1 := (mul_one _).symm
      _ ≤ pauliExpect ρ (f v) ^ 2 * (t * ⟪c, u v⟫ ^ 2) :=
          mul_le_mul_of_nonneg_left (h v) (sq_nonneg _)
      _ = t * pauliExpect ρ (f v) ^ 2 * ⟪c, u v⟫ ^ 2 := by ring
  have hS_sq : S ^ 2 ≤ t * S := by linarith
  exact le_of_mul_le_mul_right (by simpa [sq] using hS_sq) hS_pos

end BetaProperties

end Papers.arxiv_2608_20113
