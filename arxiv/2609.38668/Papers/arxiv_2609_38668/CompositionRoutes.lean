module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.CompositionHybrids

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Route 1 and Route 2 Module-LWE Step Reductions (`arXiv:2609.38668v1`)

Formalizes the Route 1 (fibre-guessing `(k + 1, k)`-Module-LWE) and Route 2 (all-fibre embedding
`(k + T, k)`-Module-LWE) per-block distinguishers and adjacent-hybrid bounds used in Theorem 8.3
(`\label{thm:composition}`, lines 780–791) of Andrea Rondelli, *"Z-Sigil: A Public-Key
Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* `route1Core`, `route1Core_def`, `mlweRealPMF_bind_route1Core`,
  `mlweUniformPMF_bind_route1Core`: generic Route 1 single-fibre `(k + 1, k)`-Module-LWE embedding
  kernel and its exact real/uniform marginals.
* `prRoute1StepDist`, `prRoute1StepDist_def`, `prRoute1AvgDist`, `prRoute1AvgDist_def`,
  `pmfAcceptProb_mlweRealPMF_bind_prRoute1AvgDist`,
  `pmfAcceptProb_mlweUniformPMF_bind_prRoute1AvgDist`, `mlweDistAdv_prRoute1AvgDist`,
  `prUniformHybridGame_adj_le_route1`: Route 1 step and averaged distinguishers and `T * ε₂`
  per-block bound.
* `prRoute2StepDist`, `prRoute2StepDist_def`, `mlweRealPMF_bind_prRoute2StepDist`,
  `mlweUniformPMF_bind_prRoute2StepDist`, `mlweDistAdv_prRoute2StepDist`,
  `prUniformHybridGame_adj_le_route2`: Route 2 `(k + T, k)`-Module-LWE distinguisher and `ε₃`
  per-block bound.

## Source correspondence

* Section 8.1, Theorem 8.3 proof (`\label{thm:composition}`, lines 780–791): Route 1 and Route 2
  single-block reductions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

open scoped Papers.arxiv_2609_38668

/-! ### Matrix decompositions and Route 1 / Route 2 Module-LWE kernels -/

section RouteKernels

private def route1MatrixEquiv (q n k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k) (NegacyclicRing q n) ≃
      Matrix (Fin k) (Fin k) (NegacyclicRing q n) × (Fin k → NegacyclicRing q n) where
  toFun M := ((M.submatrix Fin.castSucc id)ᵀ, M (Fin.last k))
  invFun Az :=
    Matrix.of (@Fin.snoc k (fun _ ↦ Fin k → NegacyclicRing q n) (fun a c ↦ Az.1 c a) Az.2)
  left_inv M := Matrix.ext fun i c ↦ Fin.lastCases
    (by simp [@Fin.snoc_last k (fun _ ↦ Fin k → NegacyclicRing q n)])
    (fun a ↦ by simp [@Fin.snoc_castSucc k (fun _ ↦ Fin k → NegacyclicRing q n)]) i
  right_inv Az := Prod.ext
    (Matrix.ext fun i j ↦ by simp [@Fin.snoc_castSucc k (fun _ ↦ Fin k → NegacyclicRing q n)])
    (funext fun a ↦ by simp [@Fin.snoc_last k (fun _ ↦ Fin k → NegacyclicRing q n)])

private lemma route1Equiv_submatrix {q n k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (z : Fin k → NegacyclicRing q n) :
    (((route1MatrixEquiv q n k).symm (A, z)).submatrix Fin.castSucc id)ᵀ = A :=
  Matrix.ext fun _ _ ↦ by
    simp [route1MatrixEquiv, @Fin.snoc_castSucc k (fun _ ↦ Fin k → NegacyclicRing q n)]

private lemma route1Equiv_last {q n k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (z : Fin k → NegacyclicRing q n) :
    ((route1MatrixEquiv q n k).symm (A, z)) (Fin.last k) = z :=
  funext fun _ ↦ by
    simp [route1MatrixEquiv, @Fin.snoc_last k (fun _ ↦ Fin k → NegacyclicRing q n)]

private def route2MatrixEquiv (q n k T : ℕ) :
    Matrix (Fin (k + T)) (Fin k) (NegacyclicRing q n) ≃ PublicKey q n k T where
  toFun M := ((M.submatrix (Fin.castAdd T) id)ᵀ, fun t a ↦ M (Fin.natAdd k t) a)
  invFun pk := Matrix.of (Fin.append (fun a c ↦ pk.1 c a) pk.2)
  left_inv M := Matrix.ext fun i c ↦ Fin.addCases
    (fun _ ↦ by simp [Fin.append_left]) (fun _ ↦ by simp [Fin.append_right]) i
  right_inv pk := Prod.ext (Matrix.ext fun _ _ ↦ by simp [Fin.append_left])
    (funext fun _ ↦ funext fun _ ↦ by simp [Fin.append_right])

private lemma route2Equiv_castAdd {q n k T : ℕ} (pk : PublicKey q n k T) :
    (((route2MatrixEquiv q n k T).symm pk).submatrix (Fin.castAdd T) id)ᵀ = pk.1 :=
  Matrix.ext fun _ _ ↦ by simp [route2MatrixEquiv, Fin.append_left]

private lemma route2Equiv_natAdd {q n k T : ℕ} (pk : PublicKey q n k T) :
    (fun t a ↦ ((route2MatrixEquiv q n k T).symm pk) (Fin.natAdd k t) a) = pk.2 :=
  funext fun _ ↦ funext fun _ ↦ by simp [route2MatrixEquiv, Fin.append_right]

private lemma route1_bind_uniformMatrix {q n k : ℕ} [NeZero q] [NeZero n] {β : Type*}
    (F : Matrix (Fin (k + 1)) (Fin k) (NegacyclicRing q n) → PMF β) :
    (uniformPMF (Matrix (Fin (k + 1)) (Fin k) (NegacyclicRing q n))).bind F =
      (uniformPMF (Matrix (Fin k) (Fin k) (NegacyclicRing q n))).bind fun A ↦
        (uniformPMF (Fin k → NegacyclicRing q n)).bind fun z ↦
          F ((route1MatrixEquiv q n k).symm (A, z)) := by
  rw [uniformPMF_bind_equiv (route1MatrixEquiv q n k), ← uniformPMF_bind_map_prod, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun _ ↦ by rw [PMF.bind_map]; rfl)

private lemma route2_bind_uniformMatrix {q n k T : ℕ} [NeZero q] [NeZero n] {β : Type*}
    (F : Matrix (Fin (k + T)) (Fin k) (NegacyclicRing q n) → PMF β) :
    (uniformPMF (Matrix (Fin (k + T)) (Fin k) (NegacyclicRing q n))).bind F =
      (pkUniformPMF q n k T).bind fun pk ↦ F ((route2MatrixEquiv q n k T).symm pk) := by
  rw [uniformPMF_bind_equiv (route2MatrixEquiv q n k T), pkUniformPMF_eq_uniformPMF]

private lemma route1_mulVec_castSucc {q n k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (z r : Fin k → NegacyclicRing q n)
    (a : Fin k) :
    (((route1MatrixEquiv q n k).symm (A, z)) *ᵥ r) a.castSucc = (Aᵀ *ᵥ r) a := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change (@Fin.snoc k (fun _ ↦ Fin k → NegacyclicRing q n) (fun a c ↦ A c a) z) a.castSucc c *
    r c = Aᵀ a c * r c
  rw [@Fin.snoc_castSucc k (fun _ ↦ Fin k → NegacyclicRing q n)]; rfl

private lemma route1_mulVec_last {q n k : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (z r : Fin k → NegacyclicRing q n) :
    (((route1MatrixEquiv q n k).symm (A, z)) *ᵥ r) (Fin.last k) = vecInner z r := by
  rw [vecInner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change (@Fin.snoc k (fun _ ↦ Fin k → NegacyclicRing q n) (fun a c ↦ A c a) z) (Fin.last k) c *
    r c = z c * r c
  rw [@Fin.snoc_last k (fun _ ↦ Fin k → NegacyclicRing q n)]

private lemma route2_mulVec_castAdd {q n k T : ℕ} (pk : PublicKey q n k T)
    (r : Fin k → NegacyclicRing q n) (a : Fin k) :
    (((route2MatrixEquiv q n k T).symm pk) *ᵥ r) (Fin.castAdd T a) = (pk.1ᵀ *ᵥ r) a := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change Fin.append (fun a c ↦ pk.1 c a) pk.2 (Fin.castAdd T a) c * r c = pk.1ᵀ a c * r c
  rw [Fin.append_left]; rfl

private lemma route2_mulVec_natAdd {q n k T : ℕ} (pk : PublicKey q n k T)
    (r : Fin k → NegacyclicRing q n) (t : Fin T) :
    (((route2MatrixEquiv q n k T).symm pk) *ᵥ r) (Fin.natAdd k t) = vecInner (pk.2 t) r := by
  rw [vecInner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change Fin.append (fun a c ↦ pk.1 c a) pk.2 (Fin.natAdd k t) c * r c = pk.2 t c * r c
  rw [Fin.append_right]

/-- Generic Route 1 kernel embedding a `(k + 1, k)`-Module-LWE sample at fibre `j` of a uniform
public key `pk = (A, b)` while leaving the other `T - 1` fibres uniform. -/
def route1Core (q n k T : ℕ) [NeZero q] [NeZero n] (j : Fin T)
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) → NegacyclicRing q n → PMF Bool)
    (s : MlweSample q n (k + 1) k) : PMF Bool :=
  (finPiPMF (Function.update
    (fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)) j (PMF.pure (s.1 (Fin.last k))))).bind
    fun b ↦ K ((s.1.submatrix Fin.castSucc id)ᵀ, b) (fun a ↦ s.2 a.castSucc) (s.2 (Fin.last k))

/-- Definitional expansion of `route1Core`. -/
theorem route1Core_def (q n k T : ℕ) [NeZero q] [NeZero n] (j : Fin T)
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) → NegacyclicRing q n → PMF Bool)
    (s : MlweSample q n (k + 1) k) :
    route1Core q n k T j K s =
      (finPiPMF (Function.update (fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)) j
        (PMF.pure (s.1 (Fin.last k))))).bind fun b ↦
        K ((s.1.submatrix Fin.castSucc id)ᵀ, b) (fun a ↦ s.2 a.castSucc) (s.2 (Fin.last k)) := by
  rfl

/-- On real `(k + 1, k)`-Module-LWE samples, `route1Core ... j K` samples `pk ← pkUniformPMF` and
fresh encryption coins at fibre `j`. -/
theorem mlweRealPMF_bind_route1Core (q n k T η : ℕ) [NeZero q] [NeZero n] (j : Fin T)
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) → NegacyclicRing q n → PMF Bool) :
    (mlweRealPMF q n (k + 1) k η).bind (route1Core q n k T j K) =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (pkUniformPMF q n k T).bind fun pk ↦ (encBlockCoinsPMF n k η hn).bind fun coins ↦
        K pk (pk.1ᵀ *ᵥ redModqVec q n coins.1 + redModqVec q n coins.2.1)
          (vecInner (pk.2 j) (redModqVec q n coins.1) + redModq q n coins.2.2) := by
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [mlweRealPMF_def, pkUniformPMF_def]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [route1_bind_uniformMatrix]
  refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
  simp_rw [pmf_bind_comm (uniformPMF (Fin k → NegacyclicRing q n)) (cbdVecPMF n k η hn),
    pmf_bind_comm (uniformPMF (Fin k → NegacyclicRing q n)) (cbdVecPMF n (k + 1) η hn)]
  have hinner : ∀ (r : Fin k → NegacyclicIntRing n) (h : Fin (k + 1) → NegacyclicIntRing n),
      ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun z ↦
        route1Core q n k T j K ((route1MatrixEquiv q n k).symm (A, z),
          (route1MatrixEquiv q n k).symm (A, z) *ᵥ redModqVec q n r + redModqVec q n h)) =
      (finPiPMF fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)).bind fun b ↦
        K (A, b) (Aᵀ *ᵥ redModqVec q n r + redModqVec q n (fun a ↦ h a.castSucc))
          (vecInner (b j) (redModqVec q n r) + redModq q n (h (Fin.last k))) := fun r h ↦ by
    have hstep : ∀ z, route1Core q n k T j K ((route1MatrixEquiv q n k).symm (A, z),
        (route1MatrixEquiv q n k).symm (A, z) *ᵥ redModqVec q n r + redModqVec q n h) =
        (finPiPMF (Function.update
          (fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)) j (PMF.pure z))).bind
          fun b ↦ K (A, b) (Aᵀ *ᵥ redModqVec q n r + redModqVec q n (fun a ↦ h a.castSucc))
            (vecInner (b j) (redModqVec q n r) + redModq q n (h (Fin.last k))) := fun z ↦ by
      dsimp only [route1Core]; rw [route1Equiv_submatrix, route1Equiv_last]
      refine finPiPMF_update_pure_bind_congr _ j z _ _ fun b hbj ↦ ?_
      have h1 : (fun a : Fin k ↦ (((route1MatrixEquiv q n k).symm (A, z)) *ᵥ
          redModqVec q n r + redModqVec q n h) a.castSucc) =
          Aᵀ *ᵥ redModqVec q n r + redModqVec q n (fun a ↦ h a.castSucc) :=
        funext fun a ↦ by simp [route1_mulVec_castSucc]
      have h2 : (((route1MatrixEquiv q n k).symm (A, z)) *ᵥ
          redModqVec q n r + redModqVec q n h) (Fin.last k) =
          vecInner (b j) (redModqVec q n r) + redModq q n (h (Fin.last k)) := by
        simp [route1_mulVec_last, hbj]
      rw [h1, h2]
    simp_rw [hstep, ← PMF.bind_bind, bind_finPiPMF_update_pure, finPiPMF_uniform_update_self]
  simp_rw [hinner]
  rw [pmf_bind_comm2 (cbdVecPMF n k η hn) (cbdVecPMF n (k + 1) η hn)
    (finPiPMF fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n))]
  refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
  simp only [encBlockCoinsPMF_def, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r ↦ ?_)
  rw [cbdVecPMF_def, finPiPMF_succ_bind]
  refine congrArg (PMF.bind _) (funext fun _ ↦ congrArg (PMF.bind _) (funext fun _ ↦ ?_))
  simp [@Fin.snoc_castSucc k (fun _ ↦ NegacyclicIntRing n),
    @Fin.snoc_last k (fun _ ↦ NegacyclicIntRing n)]

/-- On uniform `(k + 1, k)`-Module-LWE samples, `route1Core ... j K` samples `pk ← pkUniformPMF`
and a uniform ciphertext pair. -/
theorem mlweUniformPMF_bind_route1Core (q n k T : ℕ) [NeZero q] [NeZero n] (j : Fin T)
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) → NegacyclicRing q n → PMF Bool) :
    (mlweUniformPMF q n (k + 1) k).bind (route1Core q n k T j K) =
      (pkUniformPMF q n k T).bind fun pk ↦
        (uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)).bind fun uv ↦
          K pk uv.1 uv.2 := by
  rw [mlweUniformPMF_def, pkUniformPMF_def]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [route1_bind_uniformMatrix]
  refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
  rw [pmf_bind_comm (uniformPMF (Fin k → NegacyclicRing q n))
    (uniformPMF (Fin (k + 1) → NegacyclicRing q n))]
  have hinner : ∀ y : Fin (k + 1) → NegacyclicRing q n,
      ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun z ↦
        route1Core q n k T j K ((route1MatrixEquiv q n k).symm (A, z), y)) =
      (finPiPMF fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)).bind fun b ↦
        K (A, b) (fun a ↦ y a.castSucc) (y (Fin.last k)) := fun y ↦ by
    have hstep : ∀ z, route1Core q n k T j K ((route1MatrixEquiv q n k).symm (A, z), y) =
        (finPiPMF (Function.update
          (fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)) j (PMF.pure z))).bind
          fun b ↦ K (A, b) (fun a ↦ y a.castSucc) (y (Fin.last k)) := fun z ↦ by
      dsimp only [route1Core]; rw [route1Equiv_submatrix, route1Equiv_last]
    simp_rw [hstep, ← PMF.bind_bind, bind_finPiPMF_update_pure, finPiPMF_uniform_update_self]
  simp_rw [hinner]
  rw [pmf_bind_comm (uniformPMF (Fin (k + 1) → NegacyclicRing q n))
    (finPiPMF fun _ : Fin T ↦ uniformPMF _)]
  refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
  rw [← finPiPMF_uniformPMF (NegacyclicRing q n) (k + 1), finPiPMF_succ_bind,
    finPiPMF_uniformPMF, ← uniformPMF_bind_map_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun u ↦ ?_); rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun v ↦ ?_)
  dsimp only [Function.comp_def]
  simp [@Fin.snoc_castSucc k (fun _ ↦ NegacyclicRing q n),
    @Fin.snoc_last k (fun _ ↦ NegacyclicRing q n)]

private def route2Core (q n k T : ℕ)
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) →
      (Fin T → NegacyclicRing q n) → PMF Bool) (s : MlweSample q n (k + T) k) : PMF Bool :=
  K ((s.1.submatrix (Fin.castAdd T) id)ᵀ, fun t a ↦ s.1 (Fin.natAdd k t) a)
    (fun a ↦ s.2 (Fin.castAdd T a)) (fun t ↦ s.2 (Fin.natAdd k t))

private lemma mlweRealPMF_bind_route2Core (q n k T η : ℕ) [NeZero q] [NeZero n]
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) →
      (Fin T → NegacyclicRing q n) → PMF Bool) :
    (mlweRealPMF q n (k + T) k η).bind (route2Core q n k T K) =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (pkUniformPMF q n k T).bind fun pk ↦ (cbdVecPMF n k η hn).bind fun r ↦
        (cbdVecPMF n k η hn).bind fun f ↦
          (finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn).bind fun g_all ↦
            K pk (pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f)
              (fun t ↦ vecInner (pk.2 t) (redModqVec q n r) + redModq q n (g_all t)) := by
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [mlweRealPMF_def]; simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [route2_bind_uniformMatrix]
  refine congrArg (PMF.bind _) (funext fun pk ↦ congrArg (PMF.bind _) (funext fun r ↦ ?_))
  rw [cbdVecPMF_def, finPiPMF_add_bind]
  refine congrArg (PMF.bind _) (funext fun f ↦ congrArg (PMF.bind _) (funext fun g_all ↦ ?_))
  dsimp only [route2Core]; rw [route2Equiv_castAdd, route2Equiv_natAdd]
  have h1 : (fun a : Fin k ↦ (((route2MatrixEquiv q n k T).symm pk) *ᵥ redModqVec q n r +
      redModqVec q n (Fin.append f g_all)) (Fin.castAdd T a)) =
      pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f := funext fun a ↦ by
    simp [route2_mulVec_castAdd, Fin.append_left]
  have h2 : (fun t : Fin T ↦ (((route2MatrixEquiv q n k T).symm pk) *ᵥ redModqVec q n r +
      redModqVec q n (Fin.append f g_all)) (Fin.natAdd k t)) =
      fun t ↦ vecInner (pk.2 t) (redModqVec q n r) + redModq q n (g_all t) := funext fun t ↦ by
    simp [route2_mulVec_natAdd, Fin.append_right]
  rw [h1, h2]

private lemma mlweUniformPMF_bind_route2Core (q n k T : ℕ) [NeZero q] [NeZero n]
    (K : PublicKey q n k T → (Fin k → NegacyclicRing q n) →
      (Fin T → NegacyclicRing q n) → PMF Bool) :
    (mlweUniformPMF q n (k + T) k).bind (route2Core q n k T K) =
      (pkUniformPMF q n k T).bind fun pk ↦
        (uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
          (finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)).bind fun w_all ↦
            K pk u w_all := by
  rw [mlweUniformPMF_def]; simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [route2_bind_uniformMatrix]; refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  rw [← finPiPMF_uniformPMF (NegacyclicRing q n) (k + T), finPiPMF_add_bind, finPiPMF_uniformPMF]
  refine congrArg (PMF.bind _) (funext fun u ↦ congrArg (PMF.bind _) (funext fun w_all ↦ ?_))
  dsimp only [route2Core]; rw [route2Equiv_castAdd, route2Equiv_natAdd]
  have h1 : (fun a : Fin k ↦ Fin.append u w_all (Fin.castAdd T a)) = u :=
    funext fun a ↦ Fin.append_left u w_all a
  have h2 : (fun t : Fin T ↦ Fin.append u w_all (Fin.natAdd k t)) = w_all :=
    funext fun t ↦ Fin.append_right u w_all t
  rw [h1, h2]

end RouteKernels

/-! ### Route 1: guessing the fibre (`(k + 1, k)`-Module-LWE) -/

section Route1Reduction

private def route1Payload (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (j : Fin T) (i : Fin (ν + ℓ))
    (pk : PublicKey q n k T) (u_i : Fin k → NegacyclicRing q n) (v_raw : NegacyclicRing q n) :
    PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (A₁ pk).bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
    (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
      let full := prependBlocks pad m
      if blockSelector H iv full i ≠ j then PMF.pure false
      else prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
        (u_i, v_raw + encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))

/-- Route 1 `(k + 1, k)`-Module-LWE step distinguisher for guessed fibre `j : Fin T` at block
`i : Fin (ν + ℓ)` (Theorem 8.3 proof, lines 780–784). -/
def prRoute1StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (j : Fin T) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + 1) k) : PMF Bool :=
  route1Core q n k T j (route1Payload q n k T η ν ℓ H A₁ A₂ j i) s

/-- Definitional expansion of `prRoute1StepDist`. -/
theorem prRoute1StepDist_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (j : Fin T) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + 1) k) :
    prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i s =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (finPiPMF (Function.update (fun _ : Fin T ↦ uniformPMF (Fin k → NegacyclicRing q n)) j
        (PMF.pure (s.1 (Fin.last k))))).bind fun b ↦
        let pk : PublicKey q n k T := ((s.1.submatrix Fin.castSucc id)ᵀ, b)
        (A₁ pk).bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
          (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
            let full := prependBlocks pad m
            if blockSelector H iv full i ≠ j then PMF.pure false
            else prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
              ((fun a ↦ s.2 a.castSucc), s.2 (Fin.last k) +
                encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c))) := by rfl

/-- Route 1 uniform-guess `(k + 1, k)`-Module-LWE distinguisher at block `i : Fin (ν + ℓ)`
sampling `j ← uniformPMF (Fin T)` before running `prRoute1StepDist` (Theorem 8.3 proof). -/
def prRoute1AvgDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + 1) k) : PMF Bool :=
  (uniformPMF (Fin T)).bind fun j ↦ prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i s

/-- Definitional expansion of `prRoute1AvgDist`. -/
theorem prRoute1AvgDist_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + 1) k) :
    prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i s =
      (uniformPMF (Fin T)).bind fun j ↦
        prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i s := by rfl

private lemma mlweRealPMF_bind_prRoute1StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (j : Fin T) (i : Fin (ν + ℓ)) :
    (mlweRealPMF q n (k + 1) k η).bind (prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i) =
      (pkUniformPMF q n k T).bind fun pk ↦ (A₁ pk).bind fun (m, st) ↦
        (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
          (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
            if blockSelector H iv (prependBlocks pad m) i ≠ j then PMF.pure false
            else hybridBlockRun q n k T η ν ℓ H A₂ i.val pk st iv (prependBlocks pad m) := by
  have hfun : prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i =
      route1Core q n k T j (route1Payload q n k T η ν ℓ H A₁ A₂ j i) := rfl
  rw [hfun, mlweRealPMF_bind_route1Core]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  dsimp only [route1Payload]
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [pmf_bind_comm_three (encBlockCoinsPMF n k η hn) (A₁ pk)
    (uniformPMF (Fin 32 → UInt8)) (uniformPMF (Fin ν → Fin n → Bool))]
  refine congrArg (PMF.bind _) (funext fun (m, st) ↦ congrArg (PMF.bind _) (funext fun iv ↦
    congrArg (PMF.bind _) (funext fun pad ↦ ?_)))
  dsimp only; by_cases hsel : blockSelector H iv (prependBlocks pad m) i ≠ j
  · simp [hsel, PMF.bind_const]
  · have hsel_eq : j = blockSelector H iv (prependBlocks pad m) i := (not_ne_iff.mp hsel).symm
    simp only [hsel, ↓reduceIte]
    simpa only [← hsel_eq] using
      encBlockCoins_bind_prHybridTail q n k T η ν ℓ H A₂ i pk st iv (prependBlocks pad m)

private lemma mlweUniformPMF_bind_prRoute1StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (j : Fin T) (i : Fin (ν + ℓ)) :
    (mlweUniformPMF q n (k + 1) k).bind (prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i) =
      (pkUniformPMF q n k T).bind fun pk ↦ (A₁ pk).bind fun (m, st) ↦
        (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
          (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
            if blockSelector H iv (prependBlocks pad m) i ≠ j then PMF.pure false
            else hybridBlockRun q n k T η ν ℓ H A₂ (i.val + 1) pk st iv
              (prependBlocks pad m) := by
  have hfun : prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i =
      route1Core q n k T j (route1Payload q n k T η ν ℓ H A₁ A₂ j i) := rfl
  rw [hfun, mlweUniformPMF_bind_route1Core]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  dsimp only [route1Payload]
  rw [pmf_bind_comm_three (uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n))
    (A₁ pk) (uniformPMF (Fin 32 → UInt8)) (uniformPMF (Fin ν → Fin n → Bool))]
  refine congrArg (PMF.bind _) (funext fun (m, st) ↦ congrArg (PMF.bind _) (funext fun iv ↦
    congrArg (PMF.bind _) (funext fun pad ↦ ?_)))
  dsimp only; by_cases hsel : blockSelector H iv (prependBlocks pad m) i ≠ j
  · simp [hsel, PMF.bind_const]
  · simp only [hsel, ↓reduceIte]
    exact uniform_bind_prHybridTail q n k T η ν ℓ H A₂ i pk st iv (prependBlocks pad m)

private lemma sum_fin_branch_acceptProb (q n k T : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    {ν ℓ : ℕ} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (iv_dist : PMF (Fin 32 → UInt8)) (pad_dist : PMF (Fin ν → Fin n → Bool)) (i : Fin (ν + ℓ))
    (R : PublicKey q n k T → (Fin ℓ → Fin n → Bool) × St → (Fin 32 → UInt8) →
      (Fin ν → Fin n → Bool) → PMF Bool) :
    (∑ j : Fin T, ((pkUniformPMF q n k T).bind fun pk ↦ (A₁ pk).bind fun mst ↦
        iv_dist.bind fun iv ↦ pad_dist.bind fun pad ↦
          if blockSelector H iv (prependBlocks pad mst.1) i ≠ j then PMF.pure false
          else R pk mst iv pad) true) =
      ((pkUniformPMF q n k T).bind fun pk ↦ (A₁ pk).bind fun mst ↦ iv_dist.bind fun iv ↦
        pad_dist.bind fun pad ↦ R pk mst iv pad) true := by
  rw [sum_fin_pmf_bind_true, PMF.bind_apply]
  refine tsum_congr fun pk ↦ congrArg (pkUniformPMF q n k T pk * ·) ?_
  rw [sum_fin_pmf_bind_true, PMF.bind_apply]
  refine tsum_congr fun mst ↦ congrArg (A₁ pk mst * ·) ?_
  rw [sum_fin_pmf_bind_true, PMF.bind_apply]
  refine tsum_congr fun iv ↦ congrArg (iv_dist iv * ·) ?_
  rw [sum_fin_pmf_bind_true, PMF.bind_apply]
  refine tsum_congr fun pad ↦ congrArg (pad_dist pad * ·) ?_
  exact sum_fin_ite_pure_false_true (blockSelector H iv (prependBlocks pad mst.1) i)
    (R pk mst iv pad)

private lemma route1Avg_acceptProb (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (P : PMF (MlweSample q n (k + 1) k)) (cutoff : ℕ)
    (hP : ∀ j : Fin T, P.bind (prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i) =
      (pkUniformPMF q n k T).bind fun pk ↦ (A₁ pk).bind fun (m, st) ↦
        (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
          (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
            if blockSelector H iv (prependBlocks pad m) i ≠ j then PMF.pure false
            else hybridBlockRun q n k T η ν ℓ H A₂ cutoff pk st iv (prependBlocks pad m)) :
    pmfAcceptProb (P.bind (prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i)) =
      (T : ℝ)⁻¹ * pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ cutoff) := by
  have hcomm : P.bind (prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i) = (uniformPMF (Fin T)).bind
      fun j ↦ P.bind (prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i) := pmf_bind_comm _ _ _
  rw [hcomm, pmfAcceptProb_uniformPMF_bind, Fintype.card_fin]
  congr 1; simp_rw [pmfAcceptProb_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ true)]
  simp_rw [hP]
  rw [sum_fin_branch_acceptProb q n k T H A₁ _ _ i (fun pk mst iv pad ↦
    hybridBlockRun q n k T η ν ℓ H A₂ cutoff pk mst.2 iv (prependBlocks pad mst.1))]
  rw [prUniformHybridGame_def]
  refine congrArg (fun x ↦ (PMF.bind (pkUniformPMF q n k T) x true).toReal) (funext fun pk ↦ ?_)
  rw [prHybridRun_def]
  simp only [hybridBlockRun_def]

/-- Exact Route 1 real acceptance probability: `(1 / T) * Pr[G_i = true]` (Theorem 8.3 proof). -/
theorem pmfAcceptProb_mlweRealPMF_bind_prRoute1AvgDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    [NeZero T] {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    pmfAcceptProb ((mlweRealPMF q n (k + 1) k η).bind
        (prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i)) =
      (T : ℝ)⁻¹ * pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i.val) :=
  route1Avg_acceptProb q n k T η ν ℓ H A₁ A₂ i _ i.val
    (fun j ↦ mlweRealPMF_bind_prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i)

/-- Exact Route 1 uniform acceptance probability: `(1 / T) * Pr[G_{i+1} = true]`
(Theorem 8.3 proof). -/
theorem pmfAcceptProb_mlweUniformPMF_bind_prRoute1AvgDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    [NeZero T] {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    pmfAcceptProb ((mlweUniformPMF q n (k + 1) k).bind
        (prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i)) =
      (T : ℝ)⁻¹ * pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (i.val + 1)) :=
  route1Avg_acceptProb q n k T η ν ℓ H A₁ A₂ i _ (i.val + 1)
    (fun j ↦ mlweUniformPMF_bind_prRoute1StepDist q n k T η ν ℓ H A₁ A₂ j i)

/-- Exact `(k + 1, k)`-Module-LWE advantage identity for `prRoute1AvgDist`:
`(1 / T) * |Pr[G_i = true] - Pr[G_{i+1} = true]|` (Theorem 8.3 proof). -/
theorem mlweDistAdv_prRoute1AvgDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    mlweDistAdv q n (k + 1) k η (prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i) =
      (T : ℝ)⁻¹ * |pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i.val) -
        pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (i.val + 1))| := by
  rw [mlweDistAdv_def, pmfDistAdv_def, pmfAcceptProb_mlweRealPMF_bind_prRoute1AvgDist,
    pmfAcceptProb_mlweUniformPMF_bind_prRoute1AvgDist, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]

/-- Route 1 per-block hybrid bound: `|Pr[G_i = true] - Pr[G_{i+1} = true]| ≤ T * ε₂` when
`prRoute1AvgDist ... i ∈ 𝒟₂` (Theorem 8.3 proof). -/
theorem prUniformHybridGame_adj_le_route1 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] [NeZero T]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    {𝒟₂ : Set (MlweSample q n (k + 1) k → PMF Bool)}
    (h𝒟₂ : prRoute1AvgDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₂) :
    |pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i.val) -
      pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (i.val + 1))| ≤
      (T : ℝ) * mlweAdv q n (k + 1) k η 𝒟₂ := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hle := mul_le_mul_of_nonneg_left (mlweDistAdv_le_mlweAdv q n (k + 1) k η h𝒟₂)
    (le_of_lt hTpos)
  rwa [mlweDistAdv_prRoute1AvgDist, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hTpos), one_mul] at hle

end Route1Reduction

/-! ### Route 2: embedding every fibre at once (`(k + T, k)`-Module-LWE) -/

section Route2Reduction

private def route2Payload (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (pk : PublicKey q n k T) (u_i : Fin k → NegacyclicRing q n)
    (v_all : Fin T → NegacyclicRing q n) : PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (A₁ pk).bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
    (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
      let full := prependBlocks pad m
      prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
        (u_i, v_all (blockSelector H iv full i) +
          encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))

/-- Route 2 `(k + T, k)`-Module-LWE step distinguisher at block `i : Fin (ν + ℓ)`, embedding all
`T` public fibres simultaneously with zero guessing loss (Theorem 8.3 proof, lines 786–791). -/
def prRoute2StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + T) k) : PMF Bool :=
  route2Payload q n k T η ν ℓ H A₁ A₂ i
    ((s.1.submatrix (Fin.castAdd T) id)ᵀ, fun t a ↦ s.1 (Fin.natAdd k t) a)
    (fun a ↦ s.2 (Fin.castAdd T a)) (fun t ↦ s.2 (Fin.natAdd k t))

/-- Definitional expansion of `prRoute2StepDist`. -/
theorem prRoute2StepDist_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (s : MlweSample q n (k + T) k) :
    prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i s =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      let pk : PublicKey q n k T :=
        ((s.1.submatrix (Fin.castAdd T) id)ᵀ, fun t a ↦ s.1 (Fin.natAdd k t) a)
      (A₁ pk).bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
          let full := prependBlocks pad m
          prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
            ((fun a ↦ s.2 (Fin.castAdd T a)), s.2 (Fin.natAdd k (blockSelector H iv full i)) +
              encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c))) := by
  rfl

private lemma route2_real_pad_step (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (i : Fin (ν + ℓ)) (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8)
    (full : Fin (ν + ℓ) → Fin n → Bool) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    ((cbdVecPMF n k η hn).bind fun r ↦ (cbdVecPMF n k η hn).bind fun f ↦
      (finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn).bind fun g_all ↦
        prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
          (pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f,
            vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n r) +
              redModq q n (g_all (blockSelector H iv full i)) +
              encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))) =
      hybridBlockRun q n k T η ν ℓ H A₂ i.val pk st iv full := by
  intro hn
  let tail (u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :=
    prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
      (u, v + encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))
  have heval : ∀ r f : Fin k → NegacyclicIntRing n,
      ((finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn).bind fun g_all ↦
        tail (pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f)
          (vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n r) +
            redModq q n (g_all (blockSelector H iv full i)))) =
      (cbdPolyPMF n η hn).bind fun g ↦ tail (pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f)
        (vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n r) + redModq q n g) :=
    fun r f ↦ finPiPMF_eval_bind (fun _ : Fin T ↦ cbdPolyPMF n η hn) (blockSelector H iv full i)
      (fun g ↦ tail (pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f)
        (vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n r) + redModq q n g))
  change ((cbdVecPMF n k η hn).bind fun r ↦ (cbdVecPMF n k η hn).bind fun f ↦
    (finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn).bind fun g_all ↦
      tail _ (vecInner _ _ + redModq q n (g_all (blockSelector H iv full i)))) = _
  simp_rw [heval]
  have hcoins : ((cbdVecPMF n k η hn).bind fun r ↦ (cbdVecPMF n k η hn).bind fun f ↦
      (cbdPolyPMF n η hn).bind fun g ↦ tail (pk.1ᵀ *ᵥ redModqVec q n r + redModqVec q n f)
        (vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n r) + redModq q n g)) =
      (encBlockCoinsPMF n k η hn).bind fun coins ↦
        tail (pk.1ᵀ *ᵥ redModqVec q n coins.1 + redModqVec q n coins.2.1)
          (vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n coins.1) +
            redModq q n coins.2.2) := by
    simp only [encBlockCoinsPMF_def, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hcoins]
  exact encBlockCoins_bind_prHybridTail q n k T η ν ℓ H A₂ i pk st iv full

/-- On real `(k + T, k)`-Module-LWE samples, `prRoute2StepDist ... i` simulates
`prUniformHybridGame ... i.val` (Theorem 8.3 proof). -/
theorem mlweRealPMF_bind_prRoute2StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    (mlweRealPMF q n (k + T) k η).bind (prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i) =
      prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i.val := by
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hfun : prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i =
      route2Core q n k T (route2Payload q n k T η ν ℓ H A₁ A₂ i) := rfl
  rw [hfun, mlweRealPMF_bind_route2Core, prUniformHybridGame_def]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  dsimp only [route2Payload]; rw [prHybridRun_def]
  rw [pmf_bind_comm3 (cbdVecPMF n k η hn) (cbdVecPMF n k η hn)
    (finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn) (A₁ pk)]
  refine congrArg (PMF.bind _) (funext fun (m, st) ↦ ?_)
  rw [pmf_bind_comm3 (cbdVecPMF n k η hn) (cbdVecPMF n k η hn)
    (finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn) (uniformPMF (Fin 32 → UInt8))]
  refine congrArg (PMF.bind _) (funext fun iv ↦ ?_)
  rw [pmf_bind_comm3 (cbdVecPMF n k η hn) (cbdVecPMF n k η hn)
    (finPiPMF fun _ : Fin T ↦ cbdPolyPMF n η hn) (uniformPMF (Fin ν → Fin n → Bool))]
  refine congrArg (PMF.bind _) (funext fun pad ↦ ?_)
  rw [← hybridBlockRun_def]
  exact route2_real_pad_step q n k T η ν ℓ H A₂ i pk st iv (prependBlocks pad m)

private lemma route2_unif_pad_step (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (i : Fin (ν + ℓ)) (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8)
    (full : Fin (ν + ℓ) → Fin n → Bool) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
      (finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)).bind fun w_all ↦
        prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
          (u, w_all (blockSelector H iv full i) +
            encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))) =
      hybridBlockRun q n k T η ν ℓ H A₂ (i.val + 1) pk st iv full := by
  intro hn
  let tail (u : Fin k → NegacyclicRing q n) (v : NegacyclicRing q n) :=
    prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
      (u, v + encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))
  have heval : ∀ u : Fin k → NegacyclicRing q n,
      ((finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)).bind fun w_all ↦
        tail u (w_all (blockSelector H iv full i))) =
      (uniformPMF (NegacyclicRing q n)).bind fun v ↦ tail u v := fun u ↦
    finPiPMF_eval_bind (fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n))
      (blockSelector H iv full i) (fun v ↦ tail u v)
  change ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
    (finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)).bind fun w_all ↦
      tail u (w_all (blockSelector H iv full i))) = _
  simp_rw [heval]
  have hflat : ((uniformPMF (Fin k → NegacyclicRing q n)).bind fun u ↦
      (uniformPMF (NegacyclicRing q n)).bind fun v ↦ tail u v) =
      (uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)).bind
        fun uv ↦ tail uv.1 uv.2 := by
    rw [← uniformPMF_bind_map_prod, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun _ ↦ by rw [PMF.bind_map]; rfl)
  rw [hflat]
  exact uniform_bind_prHybridTail q n k T η ν ℓ H A₂ i pk st iv full

/-- On uniform `(k + T, k)`-Module-LWE samples, `prRoute2StepDist ... i` simulates
`prUniformHybridGame ... (i.val + 1)` (Theorem 8.3 proof). -/
theorem mlweUniformPMF_bind_prRoute2StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    (mlweUniformPMF q n (k + T) k).bind (prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i) =
      prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (i.val + 1) := by
  have hfun : prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i =
      route2Core q n k T (route2Payload q n k T η ν ℓ H A₁ A₂ i) := rfl
  rw [hfun, mlweUniformPMF_bind_route2Core, prUniformHybridGame_def]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  dsimp only [route2Payload]; rw [prHybridRun_def]
  rw [pmf_bind_comm2 (uniformPMF (Fin k → NegacyclicRing q n))
    (finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)) (A₁ pk)]
  refine congrArg (PMF.bind _) (funext fun (m, st) ↦ ?_)
  rw [pmf_bind_comm2 (uniformPMF (Fin k → NegacyclicRing q n))
    (finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)) (uniformPMF (Fin 32 → UInt8))]
  refine congrArg (PMF.bind _) (funext fun iv ↦ ?_)
  rw [pmf_bind_comm2 (uniformPMF (Fin k → NegacyclicRing q n))
    (finPiPMF fun _ : Fin T ↦ uniformPMF (NegacyclicRing q n)) (uniformPMF (Fin ν → Fin n → Bool))]
  refine congrArg (PMF.bind _) (funext fun pad ↦ ?_)
  rw [← hybridBlockRun_def]
  exact route2_unif_pad_step q n k T η ν ℓ H A₂ i pk st iv (prependBlocks pad m)

/-- Exact `(k + T, k)`-Module-LWE advantage identity for `prRoute2StepDist`:
`|Pr[G_i = true] - Pr[G_{i+1} = true]|` (Theorem 8.3 proof). -/
theorem mlweDistAdv_prRoute2StepDist (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ)) :
    mlweDistAdv q n (k + T) k η (prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i) =
      |pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i.val) -
        pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (i.val + 1))| := by
  rw [mlweDistAdv_def, pmfDistAdv_def, mlweRealPMF_bind_prRoute2StepDist,
    mlweUniformPMF_bind_prRoute2StepDist]

/-- Route 2 per-block hybrid bound: `|Pr[G_i = true] - Pr[G_{i+1} = true]| ≤ ε₃` when
`prRoute2StepDist ... i ∈ 𝒟₃` (Theorem 8.3 proof, valid for all `T : ℕ`). -/
theorem prUniformHybridGame_adj_le_route2 (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    {𝒟₃ : Set (MlweSample q n (k + T) k → PMF Bool)}
    (h𝒟₃ : prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i ∈ 𝒟₃) :
    |pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i.val) -
      pmfAcceptProb (prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (i.val + 1))| ≤
      mlweAdv q n (k + T) k η 𝒟₃ := by
  rw [← mlweDistAdv_prRoute2StepDist q n k T η ν ℓ H A₁ A₂ i]
  exact mlweDistAdv_le_mlweAdv q n (k + T) k η h𝒟₃

end Route2Reduction

end Papers.arxiv_2609_38668

end
