module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.LocalTwirl

import Mathlib.Tactic.Positivity

/-!
# Projective Layer Invariance and Twirl Reduction $\phi^{(n)} \circ M_{\mathrm{circ}}$

This module constructs the parallel single-qubit local twirl layer distribution
`localTwirlLayerPMF` and proves that for any bi-invariant two-qubit gate distribution $p_2$, the
single-layer second moment operator satisfies $\phi^{(n)} \circ M_{\mathrm{circ}, p_2} =
M_{\mathrm{circ}, p_2}$ and $M_{\mathrm{circ}, p_2} \circ \phi^{(n)} = M_{\mathrm{circ}, p_2}$
(Section 2.2, line 411) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and Jingtong Sun,
*Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.localTwirlLayerPMF`: uniform parallel single-qubit Clifford twirl
  `PMF` over `Fin n → ↥H`.
* `Papers.arxiv_2608_18536.multiTwirlOp_secondMomentOp_randomMatchingLayerDist`,
  `Papers.arxiv_2608_18536.secondMomentOp_randomMatchingLayerDist_multiTwirlOp`: left and right
  invariance of $M_{\mathrm{circ}, p_2}$ under $\phi^{(n)}$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.2 (lines 410–412): `localTwirlLayerPMF`,
    `multiTwirlOp_secondMomentOp_randomMatchingLayerDist`,
    `secondMomentOp_randomMatchingLayerDist_multiTwirlOp`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ENNReal Kronecker

namespace Papers.arxiv_2608_18536

private lemma secondMomentOp_eq_tsum_map_toProjMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {p : PMF (Matrix α α ℂ)} (hp : ∀ U ∈ p.support, U ∈ Matrix.unitaryGroup α ℂ)
    (M : Matrix (α × α) (α × α) ℂ) (i j : α × α) :
    secondMomentOp p M i j =
      ∑' m : ProjectiveMatrix α, ((PMF.map toProjMatrix p m).toReal : ℂ) *
        projConjPairMatrix m M i j := by
  have hmap : PMF.map toProjMatrix p = p.bind fun U ↦ PMF.pure (toProjMatrix U) := rfl
  rw [secondMomentOp_apply, hmap]
  have hb := tsum_pmf_bind_bounded p (fun U ↦ PMF.pure (toProjMatrix U))
    (fun m ↦ projConjPairMatrix m M i j) (∑ a : α × α, ∑ b : α × α, ‖M a b‖)
    fun U hU m hm ↦ by
      rw [PMF.mem_support_pure_iff] at hm; subst hm
      rw [projConjPairMatrix_toProjMatrix]
      exact norm_conjPairMatrix_le (hp U hU) M i j
  refine (hb.trans (tsum_congr fun U ↦ ?_)).symm
  rw [tsum_eq_single (toProjMatrix U) (fun m hm ↦ by simp [PMF.pure_apply, hm])]
  simp

private lemma secondMomentOp_eq_of_map_toProjMatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    {p₁ p₂ : PMF (Matrix α α ℂ)}
    (hp₁ : ∀ U ∈ p₁.support, U ∈ Matrix.unitaryGroup α ℂ)
    (hp₂ : ∀ U ∈ p₂.support, U ∈ Matrix.unitaryGroup α ℂ)
    (hmap : PMF.map toProjMatrix p₁ = PMF.map toProjMatrix p₂)
    (M : Matrix (α × α) (α × α) ℂ) :
    secondMomentOp p₁ M = secondMomentOp p₂ M := by
  ext i j
  rw [secondMomentOp_eq_tsum_map_toProjMatrix hp₁ M i j,
    secondMomentOp_eq_tsum_map_toProjMatrix hp₂ M i j, hmap]

/-- Parallel single-qubit twirl layer `PMF` averaging uniformly over `Fin n → ↥H`. -/
def localTwirlLayerPMF (n : ℕ) (H : Subgroup ProjectiveClifford1) [Fintype ↥H] :
    PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  (PMF.uniformFintype (Fin n → ↥H)).map fun f ↦
    Matrix.piKronecker fun i ↦ projCliffordRep (f i).1

private lemma isClifford_of_mem_localTwirlLayerPMF {n : ℕ}
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : U ∈ (localTwirlLayerPMF n H).support) : IsClifford U := by
  rw [localTwirlLayerPMF, PMF.mem_support_map_iff] at hU
  rcases hU with ⟨f, _, rfl⟩
  exact IsCliffordSingle.piKronecker fun i ↦ isCliffordSingle_projCliffordRep (f i).1

private lemma secondMomentOp_localTwirlLayerPMF {n : ℕ}
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    secondMomentOp (localTwirlLayerPMF n H) M = multiTwirlOp H M := by
  let p := PMF.uniformFintype (Fin n → ↥H)
  let f : (Fin n → ↥H) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun g ↦ Matrix.piKronecker fun i ↦ projCliffordRep (g i).1
  have hf : ∀ g ∈ p.support, f g ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun g _ ↦
    (IsCliffordSingle.piKronecker fun i ↦ isCliffordSingle_projCliffordRep (g i).1).1
  rw [localTwirlLayerPMF]
  change secondMomentOp (p.map f) M = multiTwirlOp H M
  rw [secondMomentOp_map p f hf M]
  ext i j
  rw [Matrix.of_apply, multiTwirlOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    tsum_fintype]
  have hconst : ∀ g : Fin n → ↥H,
      ((p g).toReal : ℂ) = ((Fintype.card (Fin n → ↥H) : ℂ))⁻¹ := fun g ↦ by
    simp [p, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  simp_rw [hconst, ← Finset.mul_sum]
  rfl

private lemma pmfFinPi_uniformFintype {α : Type*} [Fintype α] [Nonempty α] :
    ∀ m : ℕ, pmfFinPi (fun _ : Fin m ↦ PMF.uniformFintype α) = PMF.uniformFintype (Fin m → α)
  | 0 => by
    ext f
    have hf : f = Fin.elim0 := Subsingleton.elim _ _
    subst hf; simp [pmfFinPi_zero, PMF.uniformFintype_apply]
  | m + 1 => by
    ext f
    rw [pmfFinPi_apply]
    simp_rw [PMF.uniformFintype_apply]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

private def projMatchingLayer {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (g : Fin (n / 2) → ProjectiveMatrix (Fin 2 → Fin 2)) : ProjectiveMatrix (Fin n → Fin 2) :=
  toProjMatrix (matchingLayerMatrix hn σ fun k ↦ Quotient.out (g k))

private lemma projMatchingLayer_toProjMatrix {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    projMatchingLayer hn σ (fun k ↦ toProjMatrix (G k)) =
      toProjMatrix (matchingLayerMatrix hn σ G) := by
  have hrep : ∀ k : Fin (n / 2), ∃ z : ℂ, ‖z‖ = 1 ∧
      Quotient.out (toProjMatrix (G k)) = z • G k := fun k ↦
    toProjMatrix_eq_iff.mp (Quotient.out_eq (toProjMatrix (G k)))
  choose z hz hG using hrep
  apply Quotient.sound
  refine ⟨∏ k : Fin (n / 2), z k, ?_, ?_⟩
  · rw [norm_prod]; exact Finset.prod_eq_one fun k _ ↦ hz k
  · ext x y
    simp only [matchingLayerMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      (∏ k : Fin (n / 2), Quotient.out (toProjMatrix (G k))
          ((pairTupleEquiv hn σ).symm x k) ((pairTupleEquiv hn σ).symm y k))
        = ∏ k : Fin (n / 2), (z k * G k
            ((pairTupleEquiv hn σ).symm x k) ((pairTupleEquiv hn σ).symm y k)) :=
          Finset.prod_congr rfl fun k _ ↦ by rw [hG k, Matrix.smul_apply, smul_eq_mul]
      _ = (∏ k : Fin (n / 2), z k) *
            ∏ k : Fin (n / 2), G k
              ((pairTupleEquiv hn σ).symm x k) ((pairTupleEquiv hn σ).symm y k) :=
          Finset.prod_mul_distrib

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) : p.bind (fun _ ↦ q) = q := by
  ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private def twirlPairSplitEquiv {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (H : Subgroup ProjectiveClifford1) :
    (Fin n → ↥H) ≃ (Fin (n / 2) → ↥H × ↥H) where
  toFun f k := (f (σ (slotPairEquiv hn (k, 0))), f (σ (slotPairEquiv hn (k, 1))))
  invFun g i :=
    let ka := ((slotPairEquiv hn).trans σ).symm i
    if ka.2 = 0 then (g ka.1).1 else (g ka.1).2
  left_inv f := funext fun i ↦ by
    dsimp only
    have happ := ((slotPairEquiv hn).trans σ).apply_symm_apply i
    rcases (by simp only [Fin.ext_iff]; omega :
        (((slotPairEquiv hn).trans σ).symm i).2 = 0 ∨
          (((slotPairEquiv hn).trans σ).symm i).2 = 1) with h0 | h1
    · simp only [h0, ↓reduceIte]; congr 1
      exact (congrArg (fun a ↦ σ (slotPairEquiv hn
        ((((slotPairEquiv hn).trans σ).symm i).1, a))) h0.symm).trans happ
    · have hne : (((slotPairEquiv hn).trans σ).symm i).2 ≠ 0 := by rw [h1]; decide
      simp only [hne, ↓reduceIte]; congr 1
      exact (congrArg (fun a ↦ σ (slotPairEquiv hn
        ((((slotPairEquiv hn).trans σ).symm i).1, a))) h1.symm).trans happ
  right_inv g := funext fun k ↦ by
    dsimp only
    have h0 := ((slotPairEquiv hn).trans σ).symm_apply_apply (k, 0)
    have h1 := ((slotPairEquiv hn).trans σ).symm_apply_apply (k, 1)
    change ((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k, 0))) = (k, 0) at h0
    change ((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k, 1))) = (k, 1) at h1
    exact Prod.ext (by rw [h0]; rfl) (by rw [h1]; simp)

private lemma localTwirlLayerPMF_eq_matchingLayer {n : ℕ} (hn : Even n)
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H] (σ : Equiv.Perm (Fin n)) :
    localTwirlLayerPMF n H =
      (pmfFinPi (fun _ : Fin (n / 2) ↦ PMF.uniformFintype (↥H × ↥H))).map
        (fun g ↦ matchingLayerMatrix hn σ fun k ↦
          Matrix.piKronecker ![projCliffordRep (g k).1.1, projCliffordRep (g k).2.1]) := by
  let e := twirlPairSplitEquiv hn σ H
  have he_unif : (PMF.uniformFintype (Fin n → ↥H)).map e =
      pmfFinPi (fun _ : Fin (n / 2) ↦ PMF.uniformFintype (↥H × ↥H)) := by
    have hunif : (PMF.uniformFintype (Fin n → ↥H)).map e =
        PMF.uniformFintype (Fin (n / 2) → ↥H × ↥H) := by
      ext y; rw [PMF.map_apply, tsum_eq_single (e.symm y)]
      · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
      · intro x hx
        have hne : y ≠ e x := fun h ↦ hx (e.injective (e.apply_symm_apply y ▸ h).symm)
        simp [hne]
    rw [hunif, pmfFinPi_uniformFintype]
  rw [localTwirlLayerPMF, ← he_unif, PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformFintype (Fin n → ↥H))) (funext fun f ↦ ?_)
  change Matrix.piKronecker (fun i ↦ projCliffordRep (f i).1) =
    matchingLayerMatrix hn σ fun k ↦
      Matrix.piKronecker ![projCliffordRep (e f k).1.1, projCliffordRep (e f k).2.1]
  rw [← matchingLayerMatrix_piKronecker_single hn σ (fun i ↦ projCliffordRep (f i).1)]
  congr 1; funext k; congr 1; funext a; fin_cases a <;> rfl

private lemma twirl_matchingLayer_invariant {n : ℕ} (hn : Even n)
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hInv : ∀ (h₁ h₂ : ProjectiveClifford1), h₁ ∈ H → h₂ ∈ H →
      PMF.map (fun g ↦ projTensor (projectiveUnitaryToMatrix h₁.1)
        (projectiveUnitaryToMatrix h₂.1) * g) (PMF.map toProjMatrix p₂) =
      PMF.map toProjMatrix p₂)
    (σ : Equiv.Perm (Fin n)) :
    PMF.map toProjMatrix
        (((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)).bind fun V ↦
          (localTwirlLayerPMF n H).bind fun Γ ↦ PMF.pure (Γ * V)) =
      PMF.map toProjMatrix
        ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)) := by
  let singleMat : ↥H × ↥H → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun ab ↦
    Matrix.piKronecker ![projCliffordRep ab.1.1, projCliffordRep ab.2.1]
  rw [localTwirlLayerPMF_eq_matchingLayer hn H σ]
  simp only [PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  rw [PMF.bind_comm]
  have hinner : ∀ g : Fin (n / 2) → ↥H × ↥H,
      ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).bind fun G ↦
        PMF.pure (toProjMatrix (matchingLayerMatrix hn σ (fun k ↦ singleMat (g k)) *
          matchingLayerMatrix hn σ G))) =
      ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map fun G ↦
        toProjMatrix (matchingLayerMatrix hn σ G)) := fun g ↦ by
    have hmul : ∀ G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        toProjMatrix (matchingLayerMatrix hn σ (fun k ↦ singleMat (g k)) *
            matchingLayerMatrix hn σ G) =
          projMatchingLayer hn σ
            (fun k ↦ toProjMatrix (singleMat (g k)) * toProjMatrix (G k)) := by
      intro G
      rw [matchingLayerMatrix_mul, ← projMatchingLayer_toProjMatrix]
      exact congrArg (projMatchingLayer hn σ) (funext fun k ↦ toProjMatrix_mul _ _)
    simp_rw [hmul]
    have hzip :
        (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).bind (fun G ↦
          PMF.pure (projMatchingLayer hn σ
            (fun k ↦ toProjMatrix (singleMat (g k)) * toProjMatrix (G k)))) =
        (pmfFinPi (fun k : Fin (n / 2) ↦
          PMF.map (fun m ↦ projTensor (projectiveUnitaryToMatrix (g k).1.1)
              (projectiveUnitaryToMatrix (g k).2.1) * m)
            (PMF.map toProjMatrix p₂))).map (projMatchingLayer hn σ) := by
      have hmap_pi :
          (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (fun G k ↦
            toProjMatrix (singleMat (g k)) * toProjMatrix (G k)) =
          pmfFinPi (fun k : Fin (n / 2) ↦
            PMF.map (fun m ↦ projTensor (projectiveUnitaryToMatrix (g k).1.1)
                (projectiveUnitaryToMatrix (g k).2.1) * m)
              (PMF.map toProjMatrix p₂)) := by
        have h1 := pmfFinPi_map (fun _ : Fin (n / 2) ↦ p₂)
          (fun k U ↦ toProjMatrix (singleMat (g k)) * toProjMatrix U)
        rw [h1]
        refine congrArg pmfFinPi (funext fun k ↦ ?_)
        rw [PMF.map_comp]
        refine congrArg (PMF.map · p₂) (funext fun G₀ ↦ ?_)
        change toProjMatrix (singleMat (g k)) * toProjMatrix G₀ =
          projTensor (projectiveUnitaryToMatrix (g k).1.1)
            (projectiveUnitaryToMatrix (g k).2.1) * toProjMatrix G₀
        dsimp [singleMat]
        rw [← toProjMatrix_projCliffordRep, ← toProjMatrix_projCliffordRep, projTensor_toProjMatrix]
      rw [← hmap_pi, PMF.map_comp]; rfl
    rw [hzip]
    have hcongr :
        (fun k : Fin (n / 2) ↦
          PMF.map (fun m ↦ projTensor (projectiveUnitaryToMatrix (g k).1.1)
              (projectiveUnitaryToMatrix (g k).2.1) * m)
            (PMF.map toProjMatrix p₂)) =
        fun _ : Fin (n / 2) ↦ PMF.map toProjMatrix p₂ := funext fun k ↦
      hInv (g k).1.1 (g k).2.1 (g k).1.2 (g k).2.2
    rw [hcongr, ← pmfFinPi_map, PMF.map_comp]
    refine congrArg (PMF.map · (pmfFinPi fun _ : Fin (n / 2) ↦ p₂)) (funext fun G ↦ ?_)
    exact projMatchingLayer_toProjMatrix hn σ G
  refine (congrArg (PMF.bind _) (funext hinner)).trans ?_
  rw [pmf_bind_const]
  exact (PMF.map_comp _ _ _).symm

private lemma twirl_matchingLayer_right_invariant {n : ℕ} (hn : Even n)
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hInv : ∀ (h₁ h₂ : ProjectiveClifford1), h₁ ∈ H → h₂ ∈ H →
      PMF.map (fun g ↦ g * projTensor (projectiveUnitaryToMatrix h₁.1)
        (projectiveUnitaryToMatrix h₂.1)) (PMF.map toProjMatrix p₂) =
      PMF.map toProjMatrix p₂)
    (σ : Equiv.Perm (Fin n)) :
    PMF.map toProjMatrix
        ((localTwirlLayerPMF n H).bind fun V ↦
          ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)).bind fun Γ ↦
            PMF.pure (Γ * V)) =
      PMF.map toProjMatrix
        ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)) := by
  let singleMat : ↥H × ↥H → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun ab ↦
    Matrix.piKronecker ![projCliffordRep ab.1.1, projCliffordRep ab.2.1]
  rw [localTwirlLayerPMF_eq_matchingLayer hn H σ]
  simp only [PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  have hinner : ∀ g : Fin (n / 2) → ↥H × ↥H,
      ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).bind fun G ↦
        PMF.pure (toProjMatrix (matchingLayerMatrix hn σ G *
          matchingLayerMatrix hn σ (fun k ↦ singleMat (g k))))) =
      ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map fun G ↦
        toProjMatrix (matchingLayerMatrix hn σ G)) := fun g ↦ by
    have hmul : ∀ G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        toProjMatrix (matchingLayerMatrix hn σ G *
            matchingLayerMatrix hn σ (fun k ↦ singleMat (g k))) =
          projMatchingLayer hn σ
            (fun k ↦ toProjMatrix (G k) * toProjMatrix (singleMat (g k))) := by
      intro G
      rw [matchingLayerMatrix_mul, ← projMatchingLayer_toProjMatrix]
      exact congrArg (projMatchingLayer hn σ) (funext fun k ↦ toProjMatrix_mul _ _)
    simp_rw [hmul]
    have hzip :
        (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).bind (fun G ↦
          PMF.pure (projMatchingLayer hn σ
            (fun k ↦ toProjMatrix (G k) * toProjMatrix (singleMat (g k))))) =
        (pmfFinPi (fun k : Fin (n / 2) ↦
          PMF.map (fun m ↦ m * projTensor (projectiveUnitaryToMatrix (g k).1.1)
              (projectiveUnitaryToMatrix (g k).2.1))
            (PMF.map toProjMatrix p₂))).map (projMatchingLayer hn σ) := by
      have hmap_pi :
          (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (fun G k ↦
            toProjMatrix (G k) * toProjMatrix (singleMat (g k))) =
          pmfFinPi (fun k : Fin (n / 2) ↦
            PMF.map (fun m ↦ m * projTensor (projectiveUnitaryToMatrix (g k).1.1)
                (projectiveUnitaryToMatrix (g k).2.1))
              (PMF.map toProjMatrix p₂)) := by
        have h1 := pmfFinPi_map (fun _ : Fin (n / 2) ↦ p₂)
          (fun k U ↦ toProjMatrix U * toProjMatrix (singleMat (g k)))
        rw [h1]
        refine congrArg pmfFinPi (funext fun k ↦ ?_)
        rw [PMF.map_comp]
        refine congrArg (PMF.map · p₂) (funext fun G₀ ↦ ?_)
        change toProjMatrix G₀ * toProjMatrix (singleMat (g k)) =
          toProjMatrix G₀ * projTensor (projectiveUnitaryToMatrix (g k).1.1)
            (projectiveUnitaryToMatrix (g k).2.1)
        dsimp [singleMat]
        rw [← toProjMatrix_projCliffordRep, ← toProjMatrix_projCliffordRep, projTensor_toProjMatrix]
      rw [← hmap_pi, PMF.map_comp]; rfl
    rw [hzip]
    have hcongr :
        (fun k : Fin (n / 2) ↦
          PMF.map (fun m ↦ m * projTensor (projectiveUnitaryToMatrix (g k).1.1)
              (projectiveUnitaryToMatrix (g k).2.1))
            (PMF.map toProjMatrix p₂)) =
        fun _ : Fin (n / 2) ↦ PMF.map toProjMatrix p₂ := funext fun k ↦
      hInv (g k).1.1 (g k).2.1 (g k).1.2 (g k).2.2
    rw [hcongr, ← pmfFinPi_map, PMF.map_comp]
    refine congrArg (PMF.map · (pmfFinPi fun _ : Fin (n / 2) ↦ p₂)) (funext fun G ↦ ?_)
    exact projMatchingLayer_toProjMatrix hn σ G
  refine (congrArg (PMF.bind _) (funext hinner)).trans ?_
  rw [pmf_bind_const]
  exact (PMF.map_comp _ _ _).symm

/-- **Twirl invariance of the random matching layer (left)**: for any subgroup `H` witnessing
bi-invariance of $p_2$, $\phi^{(n)} \circ M_{\mathrm{circ}, p_2} = M_{\mathrm{circ}, p_2}$
(`arxiv_ver.tex`, line 411). -/
theorem multiTwirlOp_secondMomentOp_randomMatchingLayerDist {n : ℕ} (hn : Even n)
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂)
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (hInv : ∀ (h₁ h₂ : ProjectiveClifford1), h₁ ∈ H → h₂ ∈ H →
      PMF.map (fun g ↦ projTensor (projectiveUnitaryToMatrix h₁.1)
        (projectiveUnitaryToMatrix h₂.1) * g) (PMF.map toProjMatrix p₂) =
      PMF.map toProjMatrix p₂)
    (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    multiTwirlOp H (secondMomentOp (randomMatchingLayerDist hn p₂) M) =
      secondMomentOp (randomMatchingLayerDist hn p₂) M := by
  have hlayer : ∀ U ∈ (randomMatchingLayerDist hn p₂).support,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun U hU ↦
    (isClifford_of_mem_randomMatchingLayerDist_support hn hp₂.supp_clifford hU).1
  have htwirl : ∀ U ∈ (localTwirlLayerPMF n H).support,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun U hU ↦
    (isClifford_of_mem_localTwirlLayerPMF H hU).1
  rw [← secondMomentOp_localTwirlLayerPMF, ← secondMomentOp_bind_mul hlayer htwirl]
  refine secondMomentOp_eq_of_map_toProjMatrix_eq ?_ hlayer ?_ M
  · intro U hU
    rw [PMF.mem_support_bind_iff] at hU; rcases hU with ⟨V, hV, hU⟩
    rw [PMF.mem_support_bind_iff] at hU; rcases hU with ⟨Γ, hΓ, hU⟩
    rw [PMF.mem_support_pure_iff] at hU; subst hU
    exact Submonoid.mul_mem _ (htwirl Γ hΓ) (hlayer V hV)
  · rw [randomMatchingLayerDist_def, PMF.map_bind, PMF.map_bind, PMF.bind_bind]
    refine congrArg ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind) (funext fun σ ↦ ?_)
    rw [← PMF.map_bind]
    exact twirl_matchingLayer_invariant hn H hInv σ

/-- **Twirl invariance of the random matching layer (right)**: for any subgroup `H` witnessing
bi-invariance of $p_2$, $M_{\mathrm{circ}, p_2} \circ \phi^{(n)} = M_{\mathrm{circ}, p_2}$
(`arxiv_ver.tex`, line 411). -/
theorem secondMomentOp_randomMatchingLayerDist_multiTwirlOp {n : ℕ} (hn : Even n)
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂)
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    (hInv : ∀ (h₁ h₂ : ProjectiveClifford1), h₁ ∈ H → h₂ ∈ H →
      PMF.map (fun g ↦ g * projTensor (projectiveUnitaryToMatrix h₁.1)
        (projectiveUnitaryToMatrix h₂.1)) (PMF.map toProjMatrix p₂) =
      PMF.map toProjMatrix p₂)
    (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    secondMomentOp (randomMatchingLayerDist hn p₂) (multiTwirlOp H M) =
      secondMomentOp (randomMatchingLayerDist hn p₂) M := by
  have hlayer : ∀ U ∈ (randomMatchingLayerDist hn p₂).support,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun U hU ↦
    (isClifford_of_mem_randomMatchingLayerDist_support hn hp₂.supp_clifford hU).1
  have htwirl : ∀ U ∈ (localTwirlLayerPMF n H).support,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun U hU ↦
    (isClifford_of_mem_localTwirlLayerPMF H hU).1
  rw [← secondMomentOp_localTwirlLayerPMF, ← secondMomentOp_bind_mul htwirl hlayer]
  refine secondMomentOp_eq_of_map_toProjMatrix_eq ?_ hlayer ?_ M
  · intro U hU
    rw [PMF.mem_support_bind_iff] at hU; rcases hU with ⟨V, hV, hU⟩
    rw [PMF.mem_support_bind_iff] at hU; rcases hU with ⟨Γ, hΓ, hU⟩
    rw [PMF.mem_support_pure_iff] at hU; subst hU
    exact Submonoid.mul_mem _ (hlayer Γ hΓ) (htwirl V hV)
  · rw [randomMatchingLayerDist_def]
    calc
      PMF.map toProjMatrix ((localTwirlLayerPMF n H).bind fun V ↦
          ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
            (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)).bind fun Γ ↦
            PMF.pure (Γ * V))
        = (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
            PMF.map toProjMatrix ((localTwirlLayerPMF n H).bind fun V ↦
              ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)).bind
                fun Γ ↦ PMF.pure (Γ * V)) := by
            have hcomm : ∀ V,
                (((PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
                  (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)).bind
                    fun Γ ↦ PMF.pure (Γ * V)) =
                (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
                  ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)).bind
                    fun Γ ↦ PMF.pure (Γ * V) := fun _ ↦ PMF.bind_bind _ _ _
            rw [PMF.map_bind]
            simp_rw [hcomm, PMF.map_bind]
            rw [PMF.bind_comm]
      _ = (PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
            PMF.map toProjMatrix
              ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)) :=
            congrArg ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind)
              (funext fun σ ↦ twirl_matchingLayer_right_invariant hn H hInv σ)
      _ = PMF.map toProjMatrix
            ((PMF.uniformFintype (Equiv.Perm (Fin n))).bind fun σ ↦
              (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ)) :=
            (PMF.map_bind _ _ _).symm

end Papers.arxiv_2608_18536
