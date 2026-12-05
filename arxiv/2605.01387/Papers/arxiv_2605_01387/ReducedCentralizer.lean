module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.StackAlgebra

import Mathlib.Tactic.FinCases

/-!
# Reduced Centralizer Criterion, Realizable Parameter Types, and Middle Extension

Formalizes `\label{def:reduced-centralizer}`, realizable cube-zero
parameter types `(a, b, c; d)` with their Loewy three-layer characterization, an integer
right-inverse certificate criterion, and `\label{lem:middle-extension}` from
`arXiv:2605.01387v4` (`Stack_simplified.tex`, lines 373--575, 1303--1353, 1935--2007).
-/

public section

namespace Papers.arxiv_2605_01387

open _root_.Subalgebra _root_.Matrix _root_.IsLocalRing
open scoped Matrix

private lemma in0_eq {a b c : ℕ} (i : Fin a) :
    Matrix.threeLayerIn0 a b c i = Matrix.threeLayerEquiv a b c (.inl (.inl i)) := rfl
private lemma in1_eq {a b c : ℕ} (i : Fin b) :
    Matrix.threeLayerIn1 a b c i = Matrix.threeLayerEquiv a b c (.inl (.inr i)) := rfl
private lemma in2_eq {a b c : ℕ} (i : Fin c) :
    Matrix.threeLayerIn2 a b c i = Matrix.threeLayerEquiv a b c (.inr i) := rfl

/-! ### 1. The Reduced Centralizer Map and Submodule -/

section ReducedCentralizerDefs
variable {K : Type*} [CommRing K] {a b c d : ℕ}

/-- The reduced-centralizer linear map `\Psi_A(P, S) = (S A_i - B_i P)_{i=0}^{d-1}`. -/
def reducedCentralizerMap (A : Fin d → Matrix (Fin b) (Fin a) K)
    (B : Fin d → Matrix (Fin c) (Fin b) K) :
    (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) →ₗ[K]
      (Fin d → Matrix (Fin c) (Fin a) K) where
  toFun p i := p.2 * A i - B i * p.1
  map_add' _ _ := by
    ext i r j; simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, Pi.add_apply,
      Matrix.sub_apply, Matrix.add_apply]; ring
  map_smul' _ _ := by
    ext i j k; simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
      RingHom.id_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Definitional formula for `reducedCentralizerMap`. -/
theorem reducedCentralizerMap_def (A : Fin d → Matrix (Fin b) (Fin a) K)
    (B : Fin d → Matrix (Fin c) (Fin b) K) (p) :
    reducedCentralizerMap A B p = fun i ↦ p.2 * A i - B i * p.1 := by rfl

@[simp, grind =]
theorem reducedCentralizerMap_apply (A : Fin d → Matrix (Fin b) (Fin a) K)
    (B : Fin d → Matrix (Fin c) (Fin b) K) (p) (i : Fin d) :
    reducedCentralizerMap A B p i = p.2 * A i - B i * p.1 := by rfl

/-- The reduced centralizer `C_{\mathrm{red}}(A) = \ker \Psi_A`. -/
def reducedCentralizer (A : Fin d → Matrix (Fin b) (Fin a) K)
    (B : Fin d → Matrix (Fin c) (Fin b) K) :
    Submodule K (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) :=
  LinearMap.ker (reducedCentralizerMap A B)

/-- Definitional equation for `reducedCentralizer`. -/
theorem reducedCentralizer_def (A : Fin d → Matrix (Fin b) (Fin a) K)
    (B : Fin d → Matrix (Fin c) (Fin b) K) :
    reducedCentralizer A B = LinearMap.ker (reducedCentralizerMap A B) := by rfl

@[simp, grind =]
theorem mem_reducedCentralizer_iff {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} {p} :
    p ∈ reducedCentralizer A B ↔ ∀ i : Fin d, p.2 * A i = B i * p.1 := by
  simp only [reducedCentralizer_def, LinearMap.mem_ker, funext_iff, reducedCentralizerMap_apply,
    Pi.zero_apply, sub_eq_zero]

/-- When `B_i A_j = B_j A_i`, every generator pair `(A_i, B_i)` lies in `reducedCentralizer`. -/
theorem gen_mem_reducedCentralizer {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (hcomm : ∀ i j, B i * A j = B j * A i) (i : Fin d) :
    (A i, B i) ∈ reducedCentralizer A B := mem_reducedCentralizer_iff.mpr fun j ↦ hcomm i j

/-- A three-layer subalgebra containing the socle with middle basis `(A, B)` equals
`Matrix.threeLayerGenSubalgebra A B`. -/
theorem eq_threeLayerGenSubalgebra_of_basis
    {A_sub : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)}
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hsoc : Matrix.threeLayerSocleSubalgebra K a b c ≤ A_sub)
    (hgen : ∀ i : Fin d, Matrix.threeLayerMatrix a b c 0 (A i) (B i) 0 ∈ A_sub)
    (hdecomp : ∀ M ∈ A_sub, ∃ (α : K) (v : Fin d → K) (S : Matrix (Fin c) (Fin a) K),
      M = Matrix.threeLayerMatrix a b c α (∑ i, v i • A i) (∑ i, v i • B i) S) :
    A_sub = Matrix.threeLayerGenSubalgebra A B := by
  refine le_antisymm (fun M hM ↦ hdecomp M hM) fun M ⟨α, v, S, hM⟩ ↦ hM ▸ ?_
  have heq : Matrix.threeLayerMatrix a b c 0 (∑ i, v i • A i) (∑ i, v i • B i) 0 =
      ∑ i : Fin d, v i • Matrix.threeLayerMatrix a b c 0 (A i) (B i) 0 := by
    apply Matrix.threeLayer_mat_ext <;> intro r j <;> simp [Matrix.sum_apply]
  have hsum : Matrix.threeLayerMatrix a b c 0 (∑ i, v i • A i) (∑ i, v i • B i) 0 ∈ A_sub :=
    heq ▸ A_sub.sum_mem fun i _ ↦ A_sub.smul_mem (hgen i) (v i)
  simpa only [Matrix.threeLayerMatrix_add, add_zero, zero_add] using
    A_sub.add_mem (hsoc ⟨α, S, rfl⟩) hsum

end ReducedCentralizerDefs

/-! ### 2. Reduced Centralizer and Exact-Equality Criteria -/

section ReducedCentralizerField
variable {K : Type*} [Field K] {a b c d : ℕ}

private lemma finrank_prod_socle {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M] :
    Module.finrank K (K × M × Matrix (Fin c) (Fin a) K) = 1 + Module.finrank K M + a * c := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one, mul_comm c a, add_assoc]

private lemma finrank_dom_red :
    Module.finrank K (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) = b * (a + c) := by
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one, mul_one]; ring

/-- Linearly independent commuting generator pairs satisfy `d ≤ finrank (reducedCentralizer)`. -/
theorem le_finrank_reducedCentralizer_of_linearIndependent
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hcomm : ∀ i j, B i * A j = B j * A i) (hlin : LinearIndependent K (fun i ↦ (A i, B i))) :
    d ≤ Module.finrank K (reducedCentralizer A B) := by
  let f : (Fin d → K) →ₗ[K] reducedCentralizer A B :=
    { toFun := fun v ↦ ⟨∑ i, v i • (A i, B i),
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (gen_mem_reducedCentralizer hcomm i)⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext
        (by simp [Prod.fst_sum, add_smul, Finset.sum_add_distrib])
        (by simp [Prod.snd_sum, add_smul, Finset.sum_add_distrib]))
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero f).mpr fun v hv ↦
      funext (Fintype.linearIndependent_iff.mp hlin v (congrArg Subtype.val hv)))

private lemma mul_eq_zero_of_spanW {m : ℕ} {A : Fin d → Matrix (Fin b) (Fin a) K}
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) })
    {M : Matrix (Fin m) (Fin b) K} (hMA : ∀ k, M * A k = 0) : M = 0 := by
  have hker : Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) } ≤
      LinearMap.ker M.mulVecLin := Submodule.span_le.mpr fun _ ⟨k, v, hx⟩ ↦
    hx ▸ by simp [Matrix.mulVec_mulVec, hMA k]
  ext r j; simpa [Matrix.mulVec_single_one] using congrFun (hker (hspanW j)) r

/-- Under commutativity and `W`-spanning, linear independence of `(A, B)` implies that of `A`. -/
theorem linearIndependent_fst_of_comm_of_spanW {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (hcomm : ∀ i j, B i * A j = B j * A i)
    (hlin : LinearIndependent K (fun i ↦ (A i, B i)))
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) : LinearIndependent K A := by
  rw [Fintype.linearIndependent_iff]; intro v hv
  have hB : ∑ i, v i • B i = 0 := mul_eq_zero_of_spanW hspanW fun j ↦ by
    have h1 : (∑ i, v i • B i) * A j = B j * (∑ i, v i • A i) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcomm]
    rw [h1, hv, Matrix.mul_zero]
  exact Fintype.linearIndependent_iff.mp hlin v
    (Prod.ext (by simpa [Prod.fst_sum] using hv) (by simpa [Prod.snd_sum] using hB))

/-- Commutativity, `W`-spanning, and linear independence yield a coordinate left-inverse for `A`. -/
theorem exists_coord_of_linearIndependent {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (hcomm : ∀ i j, B i * A j = B j * A i)
    (hlin : LinearIndependent K (fun i ↦ (A i, B i)))
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) :
    ∃ coord : Matrix (Fin b) (Fin a) K →ₗ[K] (Fin d → K),
      ∀ v : Fin d → K, coord (∑ k, v k • A k) = v := by
  let f : (Fin d → K) →ₗ[K] Matrix (Fin b) (Fin a) K :=
    { toFun := fun v ↦ ∑ k, v k • A k,
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hlinA := linearIndependent_fst_of_comm_of_spanW hcomm hlin hspanW
  let e := LinearEquiv.ofInjective f ((injective_iff_map_eq_zero f).mpr fun v hv ↦ by
    change ∑ k, v k • A k = 0 at hv; exact funext (Fintype.linearIndependent_iff.mp hlinA v hv))
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range f)
  refine ⟨e.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range f) W hW), fun v ↦ ?_⟩
  change e.symm (Submodule.projectionOnto (LinearMap.range f) W hW (e v)) = v
  rw [Submodule.projectionOnto_apply_left hW (e v), e.symm_apply_apply]

/-- Dimension `1 + d + a * c` for `threeLayerGenSubalgebra` from linear independence of `(A, B)`. -/
theorem finrank_threeLayerGen_of_linearIndependent {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (hn : 1 ≤ a + b + c)
    (hlin : LinearIndependent K (fun i ↦ (A i, B i))) :
    Module.finrank K (Matrix.threeLayerGenSubalgebra A B) = 1 + d + a * c := by
  let f : (K × (Fin d → K) × Matrix (Fin c) (Fin a) K) →ₗ[K]
      Matrix.threeLayerGenSubalgebra A B :=
    { toFun := fun x ↦ ⟨Matrix.threeLayerMatrix a b c x.1 (∑ k, x.2.1 k • A k)
          (∑ k, x.2.1 k • B k) x.2.2, ⟨x.1, x.2.1, x.2.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hbij : Function.Bijective f :=
    ⟨(injective_iff_map_eq_zero f).mpr fun ⟨α, v, S⟩ h0 ↦ by
        obtain ⟨hα, hA, hB, hS⟩ := (Matrix.threeLayerMatrix_eq_iff hn).mp
          (by simpa [f] using congrArg Subtype.val h0 :
            Matrix.threeLayerMatrix a b c α (∑ k, v k • A k) (∑ k, v k • B k) S =
              Matrix.threeLayerMatrix a b c 0 0 0 0)
        have hv : v = 0 := funext (Fintype.linearIndependent_iff.mp hlin v
          (Prod.ext (by simpa [Prod.fst_sum] using hA) (by simpa [Prod.snd_sum] using hB)))
        ext <;> simp [hα, hv, hS],
      fun ⟨_, α, v, S, hM⟩ ↦ ⟨(α, v, S), Subtype.ext hM.symm⟩⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, finrank_prod_socle, Module.finrank_fin_fun]

/-- Linear equivalence `K × reducedCentralizer A B × M_{c × a}(K) ≃ₗ[K] Z(threeLayerGen A B)`. -/
noncomputable def centralizerThreeLayerGenEquiv (ha : 1 ≤ a) (hc : 1 ≤ c)
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) :
    (K × reducedCentralizer A B × Matrix (Fin c) (Fin a) K) ≃ₗ[K]
      Subalgebra.centralizer K (Matrix.threeLayerGenSubalgebra A B :
        Set (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) := by
  let f : (K × reducedCentralizer A B × Matrix (Fin c) (Fin a) K) →ₗ[K]
      Subalgebra.centralizer K (Matrix.threeLayerGenSubalgebra A B :
        Set (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) :=
    { toFun := fun x ↦ ⟨Matrix.threeLayerMatrix a b c x.1 x.2.1.1.1 x.2.1.1.2 x.2.2, by
        rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨α', v, S', rfl⟩
        have hmul : (∑ k, v k • B k) * x.2.1.1.1 = x.2.1.1.2 * (∑ k, v k • A k) := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mem_reducedCentralizer_iff.mp x.2.1.2 k]
        simp only [Matrix.threeLayerMatrix_mul, mul_comm α' x.1, hmul]
        congr 1 <;> [exact add_comm _ _; exact add_comm _ _; abel]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  refine LinearEquiv.ofBijective f
    ⟨(injective_iff_map_eq_zero f).mpr fun ⟨α, ⟨⟨P, S⟩, _⟩, R⟩ h0 ↦ by
      obtain ⟨hα, hP, hS, hR⟩ := (Matrix.threeLayerMatrix_eq_iff (by omega)).mp
        (by simpa [f] using congrArg Subtype.val h0 :
          Matrix.threeLayerMatrix a b c α P S R = Matrix.threeLayerMatrix a b c 0 0 0 0)
      ext <;> simp [hα, hP, hS, hR], fun ⟨X, hX⟩ ↦ ?_⟩
  obtain ⟨α, Q, P, S, R, rfl⟩ := Matrix.exists_threeLayer_blocks_of_commute_socle ha hc X fun S ↦
    ((Subalgebra.mem_centralizer_iff K).mp hX _
      (Matrix.threeLayerSocleSubalgebra_le_threeLayerGenSubalgebra A B ⟨0, S, rfl⟩)).symm
  have hgen (k : Fin d) : Q * A k = 0 ∧ B k * Q = 0 ∧ S * A k = B k * P :=
    (Matrix.commute_threeLayer_add_mid_iff α Q P S R (A k) (B k)).mp
      ((Subalgebra.mem_centralizer_iff K).mp hX _ (⟨0, Pi.single k 1, 0, by
        simp [Pi.single_apply]⟩ : _ ∈ Matrix.threeLayerGenSubalgebra A B)).symm
  have hQ := mul_eq_zero_of_spanW hspanW fun k ↦ (hgen k).1
  exact ⟨(α, ⟨(P, S), mem_reducedCentralizer_iff.mpr fun k ↦ (hgen k).2.2⟩, R),
    Subtype.ext (by simp [f, hQ])⟩

/-- **Proposition (`\label{prop:reduced-centralizer}`, dimension formula).** -/
theorem finrank_centralizer_threeLayerGen (ha : 1 ≤ a) (hc : 1 ≤ c)
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) :
    Module.finrank K (Subalgebra.centralizer K (Matrix.threeLayerGenSubalgebra A B :
        Set (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K))) =
      1 + a * c + Module.finrank K (reducedCentralizer A B) := by
  rw [← (centralizerThreeLayerGenEquiv ha hc hspanW).finrank_eq, finrank_prod_socle]; ring

/-- **Proposition (`\label{prop:reduced-centralizer}`, maximality criterion).** -/
theorem isMaximalCommutative_threeLayerGen_iff (ha : 1 ≤ a) (hc : 1 ≤ c)
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hcomm : ∀ i j, B i * A j = B j * A i) (hlin : LinearIndependent K (fun i ↦ (A i, B i)))
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) :
    Subalgebra.IsMaximalCommutative (Matrix.threeLayerGenSubalgebra A B) ↔
      Module.finrank K (reducedCentralizer A B) = d := by
  have hcommG := Matrix.isMulCommutative_threeLayerGen hcomm
  have hle : Matrix.threeLayerGenSubalgebra A B ≤ Subalgebra.centralizer K
      (Matrix.threeLayerGenSubalgebra A B : Set (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) :=
    fun _ hx ↦ (Subalgebra.mem_centralizer_iff K).mpr fun _ hy ↦ setLike_mul_comm hy hx
  have hdimG := finrank_threeLayerGen_of_linearIndependent (A := A) (B := B) (by omega) hlin
  have hdimC := finrank_centralizer_threeLayerGen ha hc (B := B) hspanW
  rw [Subalgebra.isMaximalCommutative_iff]
  refine ⟨fun ⟨_, hcent⟩ ↦ ?_, fun hdimR ↦ ⟨hcommG, ?_⟩⟩
  · have h := congrArg (fun S : Subalgebra K _ ↦ Module.finrank K S) hcent
    rw [hdimC, hdimG] at h; omega
  · exact Subalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle (by
      change Module.finrank K (Matrix.threeLayerGenSubalgebra A B) = Module.finrank K
        (Subalgebra.centralizer K (Matrix.threeLayerGenSubalgebra A B :
          Set (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K))); omega)).symm

/-- General form of Proposition for any commutative
three-layer subalgebra `A_sub = K I ⊕ Λ ⊕ Σ`. -/
theorem isMaximalCommutative_iff_finrank_reducedCentralizer_of_threeLayer (ha : 1 ≤ a) (hc : 1 ≤ c)
    {A_sub : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)} [IsMulCommutative A_sub]
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hsoc : Matrix.threeLayerSocleSubalgebra K a b c ≤ A_sub)
    (hgen : ∀ i : Fin d, Matrix.threeLayerMatrix a b c 0 (A i) (B i) 0 ∈ A_sub)
    (hdecomp : ∀ M ∈ A_sub, ∃ (α : K) (v : Fin d → K) (S : Matrix (Fin c) (Fin a) K),
      M = Matrix.threeLayerMatrix a b c α (∑ i, v i • A i) (∑ i, v i • B i) S)
    (hlin : LinearIndependent K (fun i ↦ (A i, B i)))
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) :
    Module.finrank K (Subalgebra.centralizer K
        (A_sub : Set (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K))) =
        1 + a * c + Module.finrank K (reducedCentralizer A B) ∧
      (Subalgebra.IsMaximalCommutative A_sub ↔ Module.finrank K (reducedCentralizer A B) = d) := by
  have hcomm : ∀ i j, B i * A j = B j * A i := fun i j ↦ by
    have h := setLike_mul_comm (hgen i) (hgen j)
    simp only [Matrix.threeLayerMatrix_mul, zero_mul, zero_smul, add_zero] at h
    simpa using congrArg Matrix.threeLayerBlock20 h
  rw [eq_threeLayerGenSubalgebra_of_basis hsoc hgen hdecomp]
  exact ⟨finrank_centralizer_threeLayerGen ha hc hspanW,
    isMaximalCommutative_threeLayerGen_iff ha hc hcomm hlin hspanW⟩

/-- **Proposition.** When `d * (a * c + 1) = b * (a + c)`,
`threeLayerGenSubalgebra A B` is maximal commutative iff `reducedCentralizerMap A B` is surjective.
-/
theorem isMaximalCommutative_threeLayerGen_iff_surjective (ha : 1 ≤ a) (hc : 1 ≤ c)
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hcomm : ∀ i j, B i * A j = B j * A i) (hlin : LinearIndependent K (fun i ↦ (A i, B i)))
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) })
    (heq : d * (a * c + 1) = b * (a + c)) :
    Subalgebra.IsMaximalCommutative (Matrix.threeLayerGenSubalgebra A B) ↔
      Function.Surjective (reducedCentralizerMap A B) := by
  rw [isMaximalCommutative_threeLayerGen_iff ha hc hcomm hlin hspanW]
  have hrn := LinearMap.finrank_range_add_finrank_ker (reducedCentralizerMap A B)
  rw [finrank_dom_red] at hrn
  have hcod : Module.finrank K (Fin d → Matrix (Fin c) (Fin a) K) = d * (a * c) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
      mul_one, mul_comm c a]
  rw [← LinearMap.range_eq_top, show LinearMap.range (reducedCentralizerMap A B) = ⊤ ↔
      Module.finrank K (LinearMap.range (reducedCentralizerMap A B)) = d * (a * c) from
    ⟨fun h ↦ by rw [h, finrank_top, hcod],
      fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hcod.symm)⟩]
  change Module.finrank K (LinearMap.ker (reducedCentralizerMap A B)) = d ↔ _
  have : d * (a * c) + d = b * (a + c) := by linarith
  omega

end ReducedCentralizerField

/-! ### 3. Realizable Parameter Types and Loewy Characterization -/

/-- A subalgebra `A ≤ M_{a + b + c}(K)` realizes the cube-zero parameter type `(a, b, c; d)`. -/
def IsCubeZeroThreeLayer {K : Type*} [Field K] (a b c d : ℕ)
    (A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) : Prop :=
  Subalgebra.IsMaximalCommutative A ∧ IsLocalRing A ∧
    (∀ [IsMulCommutative A] [IsLocalRing A], open scoped IsMulCommutative in
      Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) ∧
    Subalgebra.nilpotencyDegree A = 3 ∧
    (∀ hdeg : Subalgebra.nilpotencyDegree A = 3,
      (fun i : Fin 3 ↦ Subalgebra.loewySig A (Fin.cast hdeg.symm i)) = ![a, b, c]) ∧
    Module.finrank K A = 1 + a * c + d

/-- Definitional unfolding of `IsCubeZeroThreeLayer`. -/
@[simp, grind =]
theorem isCubeZeroThreeLayer_iff {K : Type*} [Field K] (a b c d : ℕ)
    (A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) :
    IsCubeZeroThreeLayer a b c d A ↔
      Subalgebra.IsMaximalCommutative A ∧ IsLocalRing A ∧
        (∀ [IsMulCommutative A] [IsLocalRing A], open scoped IsMulCommutative in
          Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) ∧
        Subalgebra.nilpotencyDegree A = 3 ∧
        (∀ hdeg : Subalgebra.nilpotencyDegree A = 3,
          (fun i : Fin 3 ↦ Subalgebra.loewySig A (Fin.cast hdeg.symm i)) = ![a, b, c]) ∧
        Module.finrank K A = 1 + a * c + d := by rfl

/-- A parameter type `(a, b, c; d)` is realizable over `K` if some `IsCubeZeroThreeLayer` exists. -/
def IsRealizableParamType (K : Type*) [Field K] (a b c d : ℕ) : Prop :=
  ∃ A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K),
    IsCubeZeroThreeLayer a b c d A

/-- Definitional unfolding of `IsRealizableParamType`. -/
@[simp, grind =]
theorem isRealizableParamType_iff (K : Type*) [Field K] (a b c d : ℕ) :
    IsRealizableParamType K a b c d ↔
      ∃ A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K),
        IsCubeZeroThreeLayer a b c d A := by rfl

section RealizableParamType
variable {K : Type*} [Field K] {a b c d : ℕ}

/-- Over an algebraically closed field `K`, the residue field condition is automatic. -/
theorem isRealizableParamType_iff_of_isAlgClosed [IsAlgClosed K] (a b c d : ℕ) :
    IsRealizableParamType K a b c d ↔
      ∃ A : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K),
        Subalgebra.IsMaximalCommutative A ∧ IsLocalRing A ∧ Subalgebra.nilpotencyDegree A = 3 ∧
          (∀ hdeg : Subalgebra.nilpotencyDegree A = 3,
            (fun i : Fin 3 ↦ Subalgebra.loewySig A (Fin.cast hdeg.symm i)) = ![a, b, c]) ∧
          Module.finrank K A = 1 + a * c + d := by
  refine ⟨fun ⟨A, hmax, hloc, _, hdeg, hsig, hdim⟩ ↦ ⟨A, hmax, hloc, hdeg, hsig, hdim⟩,
    fun ⟨A, hmax, hloc, hdeg, hsig, hdim⟩ ↦ ⟨A, hmax, hloc, ?_, hdeg, hsig, hdim⟩⟩
  intro _ _; open scoped IsMulCommutative in
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A)

/-- For any commutative `threeLayerGenSubalgebra` with `1 ≤ a + b + c`, `K → ResidueField` is
bijective over any field `K`. -/
theorem bijective_residueField_threeLayerGen {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (hn : 1 ≤ a + b + c)
    [IsMulCommutative (Matrix.threeLayerGenSubalgebra A B)]
    [IsLocalRing (Matrix.threeLayerGenSubalgebra A B)] :
    open scoped IsMulCommutative in Function.Bijective
      (algebraMap K (IsLocalRing.ResidueField (Matrix.threeLayerGenSubalgebra A B))) := by
  open scoped IsMulCommutative in
  let G := Matrix.threeLayerGenSubalgebra A B
  refine ⟨(algebraMap K (IsLocalRing.ResidueField G)).injective, fun y ↦ ?_⟩
  obtain ⟨R, rfl⟩ := IsLocalRing.residue_surjective y; obtain ⟨α, v, S, hR⟩ := R.2
  have hnil : IsNilpotent (R - algebraMap K G α) := ⟨3, Subtype.ext (by
    simpa [hR] using Matrix.threeLayerMatrix_sub_scalar_cube_eq_zero a b c α
      (∑ i, v i • A i) (∑ i, v i • B i) S)⟩
  have hnt : Nontrivial G := nontrivial_of_ne 0 1 fun h01 ↦
    zero_ne_one (congrFun (congrFun (congrArg Subtype.val h01) ⟨0, hn⟩) ⟨0, hn⟩)
  refine ⟨α, ?_⟩; change IsLocalRing.residue G (algebraMap K G α) = IsLocalRing.residue G R
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  simpa using (IsLocalRing.maximalIdeal G).neg_mem
    ((IsLocalRing.mem_maximalIdeal _).mpr hnil.not_isUnit)

/-- **Direct realization criterion** for `IsRealizableParamType` over any field `K`. -/
theorem isRealizableParamType_of_threeLayerGen (ha : 1 ≤ a) (hc : 1 ≤ c)
    {A : Fin d → Matrix (Fin b) (Fin a) K} {B : Fin d → Matrix (Fin c) (Fin b) K}
    (hcomm : ∀ i j, B i * A j = B j * A i) (hlin : LinearIndependent K (fun i ↦ (A i, B i)))
    (hspanW : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) })
    (hspanZ : ∀ i : Fin c, Pi.single i (1 : K) ∈
      Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) })
    (hdimRed : Module.finrank K (reducedCentralizer A B) = d) :
    IsRealizableParamType K a b c d := by
  have hn : 1 ≤ a + b + c := by omega
  obtain ⟨hdeg, hsig⟩ :=
    Matrix.nilpotencyDegree_and_loewySig_threeLayerGen ha hc hcomm hspanW hspanZ
  have hfin := finrank_threeLayerGen_of_linearIndependent (A := A) (B := B) hn hlin
  exact ⟨Matrix.threeLayerGenSubalgebra A B,
    (isMaximalCommutative_threeLayerGen_iff ha hc hcomm hlin hspanW).mpr hdimRed,
    Matrix.isLocalRing_threeLayerGen a b c hcomm hn,
    by intro _ _; exact bijective_residueField_threeLayerGen hn, hdeg, hsig, by omega⟩

private lemma algEquiv_funCongrLeft_apply {n m : ℕ} (σ : Fin n ≃ Fin m)
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin m) :
    Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K σ.symm) M i j =
      M (σ.symm i) (σ.symm j) := by
  have h := congrFun (Matrix.algEquivOfLinearEquiv_mulVec
    (LinearEquiv.funCongrLeft K K σ.symm) M (Pi.single (σ.symm j) (1 : K))) i
  rw [show (LinearEquiv.funCongrLeft K K σ.symm) (Pi.single (σ.symm j) (1 : K)) = Pi.single j 1 by
    ext x; simp [LinearEquiv.funCongrLeft, Pi.single_apply, σ.symm.injective.eq_iff],
    Matrix.mulVec_single_one] at h
  simpa [LinearEquiv.funCongrLeft, Matrix.mulVec_single_one] using h

private lemma jacobson_threeLayerGen {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (hn : 1 ≤ a + b + c)
    (hcomm : ∀ i j, B i * A j = B j * A i) (R : Matrix.threeLayerGenSubalgebra A B)
    (hR : R ∈ Ring.jacobson (Matrix.threeLayerGenSubalgebra A B)) :
    ∃ (v : Fin d → K) (S : Matrix (Fin c) (Fin a) K),
      R.1 = Matrix.threeLayerMatrix a b c 0 (∑ k, v k • A k) (∑ k, v k • B k) S := by
  let G := Matrix.threeLayerGenSubalgebra A B
  have := Matrix.isMulCommutative_threeLayerGen hcomm
  have := Matrix.isLocalRing_threeLayerGen a b c hcomm hn
  obtain ⟨α, v, S, hM⟩ := R.2
  have hα : α = 0 := by
    by_contra hα0; open scoped IsMulCommutative in
    have hnil : (R - algebraMap K G α) ^ 3 = 0 := Subtype.ext (by
      simpa [hM] using Matrix.threeLayerMatrix_sub_scalar_cube_eq_zero a b c α
        (∑ i, v i • A i) (∑ i, v i • B i) S)
    have hunit : IsUnit R := by
      rw [show R = algebraMap K G α * (1 + algebraMap K G α⁻¹ * (R - algebraMap K G α)) by
        rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα0, map_one, one_mul,
          add_sub_cancel]]
      exact ((Ne.isUnit hα0).map (algebraMap K G)).mul
        (IsNilpotent.isUnit_one_add ⟨3, by rw [mul_pow, hnil, mul_zero]⟩)
    exact (IsLocalRing.maximalIdeal_eq_jacobson (A :=
      G) ▸ hR : R ∈ IsLocalRing.maximalIdeal G) hunit
  exact ⟨v, S, by simpa [hα] using hM⟩

private lemma span_threeLayer_of_loewy {A : Fin d → Matrix (Fin b) (Fin a) K}
    {B : Fin d → Matrix (Fin c) (Fin b) K} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hcomm : ∀ i j, B i * A j = B j * A i)
    (hdeg : Subalgebra.nilpotencyDegree (Matrix.threeLayerGenSubalgebra A B) = 3)
    (hsig : (fun i : Fin 3 ↦ Subalgebra.loewySig (Matrix.threeLayerGenSubalgebra A B)
      (Fin.cast hdeg.symm i)) = ![a, b, c]) :
    (∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) ∧
    (∀ i : Fin c, Pi.single i (1 : K) ∈
      Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) }) := by
  let G := Matrix.threeLayerGenSubalgebra A B
  have hjac := jacobson_threeLayerGen (A := A) (B := B) (by omega) hcomm
  let p0 := LinearMap.funLeft K K (Matrix.threeLayerIn0 a b c)
  let p1 := LinearMap.funLeft K K (Matrix.threeLayerIn1 a b c)
  let p2 := LinearMap.funLeft K K (Matrix.threeLayerIn2 a b c)
  have hstep (k : ℕ) : Module.finrank K (Subalgebra.loewySubmodule G k ⧸
      (Subalgebra.loewySubmodule G (k + 1)).comap (Subalgebra.loewySubmodule G k).subtype) +
      Module.finrank K (Subalgebra.loewySubmodule G (k + 1)) =
      Module.finrank K (Subalgebra.loewySubmodule G k) := by
    have := (Submodule.comapSubtypeEquivOfLe (Subalgebra.loewySubmodule_succ_le G k)).finrank_eq
    have := Submodule.finrank_quotient_add_finrank
      ((Subalgebra.loewySubmodule G (k + 1)).comap (Subalgebra.loewySubmodule G k).subtype); omega
  have hdim2 : Module.finrank K (Subalgebra.loewySubmodule G 2) = c := by
    have : Module.finrank K (Subalgebra.loewySubmodule G 2 ⧸ (Subalgebra.loewySubmodule G 3).comap
        (Subalgebra.loewySubmodule G 2).subtype) = c := by
      simpa [Subalgebra.loewySig_def] using congrFun hsig 2
    have : Module.finrank K (Subalgebra.loewySubmodule G 3) = 0 := by
      rw [← hdeg, Subalgebra.loewySubmodule_nilpotencyDegree_eq_bot, _root_.finrank_bot]
    have h2 := hstep 2; simp only [Nat.reduceAdd] at h2; omega
  have hdim1 : Module.finrank K (Subalgebra.loewySubmodule G 1) = b + c := by
    have : Module.finrank K (Subalgebra.loewySubmodule G 1 ⧸ (Subalgebra.loewySubmodule G 2).comap
        (Subalgebra.loewySubmodule G 1).subtype) = b := by
      simpa [Subalgebra.loewySig_def] using congrFun hsig 1
    have h1 := hstep 1; simp only [Nat.reduceAdd] at h1; omega
  have hL1_le : Subalgebra.loewySubmodule G 1 ≤ LinearMap.ker p0 := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]
    rintro _ ⟨R, hR, w, -, rfl⟩; obtain ⟨v, S, hRe⟩ := hjac R hR
    rw [SetLike.mem_coe, LinearMap.mem_ker]; ext i
    simp [p0, hRe, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]
  have hL2_le : Subalgebra.loewySubmodule G 2 ≤ LinearMap.ker (p0.prod p1) := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]
    rintro _ ⟨R, hR, w, hw, rfl⟩; obtain ⟨v, S, hRe⟩ := hjac R hR
    have hw0 : ∀ j, w (Matrix.threeLayerIn0 a b c j) = 0 := congrFun (hL1_le hw)
    rw [SetLike.mem_coe, LinearMap.mem_ker]; apply Prod.ext <;> ext i <;>
      simp [p0, p1, hRe, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer, hw0]
  have hL1_eq : Subalgebra.loewySubmodule G 1 = LinearMap.ker p0 := by
    have h := LinearMap.finrank_range_add_finrank_ker p0
    rw [LinearMap.range_eq_top.mpr (fun u ↦ ⟨fun x ↦ match (Matrix.threeLayerEquiv a b c).symm x
      with | .inl (.inl i) => u i | _ => 0, by ext i; simp [p0, in0_eq]⟩),
      finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    exact Submodule.eq_of_le_of_finrank_eq hL1_le (by omega)
  have hL2_eq : Subalgebra.loewySubmodule G 2 = LinearMap.ker (p0.prod p1) := by
    have h := LinearMap.finrank_range_add_finrank_ker (p0.prod p1)
    rw [LinearMap.range_eq_top.mpr (fun ⟨u₀, u₁⟩ ↦ ⟨fun x ↦ match
      (Matrix.threeLayerEquiv a b c).symm x with
      | .inl (.inl i) => u₀ i | .inl (.inr i) => u₁ i | _ => 0,
      Prod.ext (by ext i; simp [p0, in0_eq]) (by ext i; simp [p1, in1_eq])⟩),
      finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    exact Submodule.eq_of_le_of_finrank_eq hL2_le (by omega)
  let spanW := Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }
  let spanZ := Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) }
  have hW_le : Subalgebra.loewySubmodule G 1 ≤ spanW.comap p1 := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]
    rintro _ ⟨R, hR, w, -, rfl⟩; obtain ⟨v, S, hRe⟩ := hjac R hR
    have hp : p1 (R.1 *ᵥ w) = (∑ k, v k • A k) *ᵥ p0 w := by
      ext j; simp [p1, p0, hRe, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]
    rw [SetLike.mem_coe, Submodule.mem_comap, hp]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, _, rfl⟩)
  have hZ_le : Subalgebra.loewySubmodule G 2 ≤ spanZ.comap p2 := by
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]
    rintro _ ⟨R₁, hR₁, w, hw, rfl⟩; obtain ⟨v₁, S₁, hR₁e⟩ := hjac R₁ hR₁
    suffices Subalgebra.loewySubmodule G 1 ≤ spanZ.comap (p2.comp R₁.1.mulVecLin) from this hw
    rw [Subalgebra.loewySubmodule_succ, Submodule.span_le]
    rintro _ ⟨R₂, hR₂, u, -, rfl⟩; obtain ⟨v₂, S₂, hR₂e⟩ := hjac R₂ hR₂
    have h2 : p2 (R₁.1 *ᵥ (R₂.1 *ᵥ u)) =
        ∑ k₁, ∑ k₂, (v₁ k₁ * v₂ k₂) • ((B k₁ * A k₂) *ᵥ p0 u) := by
      rw [Matrix.mulVec_mulVec, hR₁e, hR₂e, Matrix.threeLayerMatrix_mul]
      simp only [zero_mul, zero_smul, add_zero, zero_add]
      rw [show p2 (Matrix.threeLayerMatrix a b c 0 0 0
          ((∑ k₁, v₁ k₁ • B k₁) * (∑ k₂, v₂ k₂ • A k₂)) *ᵥ u) =
          ((∑ k₁, v₁ k₁ • B k₁) * (∑ k₂, v₂ k₂ • A k₂)) *ᵥ p0 u by
        ext j; simp [p2, p0, Matrix.mulVec, dotProduct, Matrix.sum_threeLayer]]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    change p2 (R₁.1 *ᵥ (R₂.1 *ᵥ u)) ∈ spanZ
    exact h2 ▸ Submodule.sum_mem _ fun k₁ _ ↦ Submodule.sum_mem _ fun k₂ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₁, k₂, p0 u, rfl⟩)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hmem : Pi.single (Matrix.threeLayerIn1 a b c i) (1 : K) ∈
        Subalgebra.loewySubmodule G 1 := by
      rw [hL1_eq, LinearMap.mem_ker]; ext j; simp [p0, in0_eq, in1_eq]
    exact (by ext j; simp [p1, Pi.single_apply] :
      p1 (Pi.single (Matrix.threeLayerIn1 a b c i) (1 : K)) = Pi.single i 1) ▸ hW_le hmem
  · have hmem : Pi.single (Matrix.threeLayerIn2 a b c i) (1 : K) ∈
        Subalgebra.loewySubmodule G 2 := by
      rw [hL2_eq, LinearMap.mem_ker]; apply Prod.ext <;> ext j <;>
        simp [p0, p1, in0_eq, in1_eq, in2_eq]
    exact (by ext j; simp [p2, Pi.single_apply] :
      p2 (Pi.single (Matrix.threeLayerIn2 a b c i) (1 : K)) = Pi.single i 1) ▸ hZ_le hmem

private def loewyThreeLayerEquiv (sig : Fin 3 → ℕ)
    (ha0 : sig 0 = a) (hb0 : sig 1 = b) (hc0 : sig 2 = c) :
    Fin (∑ i, sig i) ≃ Fin (a + b + c) :=
  let blkEquiv : (Σ i : Fin 3, Fin (sig i)) ≃ (Fin a ⊕ Fin b) ⊕ Fin c :=
    { toFun := fun ⟨i, x⟩ ↦
        if h0 : i.1 = 0 then .inl (.inl (x.cast (by rw [show i = 0 from Fin.ext h0]; exact ha0)))
        else if h1 : i.1 = 1 then
          .inl (.inr (x.cast (by rw [show i = 1 from Fin.ext h1]; exact hb0)))
        else .inr (x.cast (by rw [show i = 2 from Fin.ext (by omega)]; exact hc0))
      invFun := fun
        | .inl (.inl x) => ⟨0, x.cast ha0.symm⟩
        | .inl (.inr x) => ⟨1, x.cast hb0.symm⟩
        | .inr x => ⟨2, x.cast hc0.symm⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> simp
      right_inv := fun | .inl (.inl _) => by simp | .inl (.inr _) => by simp | .inr _ => by simp }
  ((Matrix.BlockScalar.blockIndexEquiv sig).symm.trans blkEquiv).trans
    (Matrix.threeLayerEquiv a b c)

private lemma threeLayer_amb_and_soc_of_loewy {r : ℕ} (sig : Fin r → ℕ) (hr : r = 3)
    (ha0 : sig (Fin.cast hr.symm 0) = a) (hb0 : sig (Fin.cast hr.symm 1) = b)
    (hc0 : sig (Fin.cast hr.symm 2) = c)
    (A₁ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))
    (hscalar : ∀ M ∈ A₁, ∃ α : K, Matrix.IsStrictlyLowerBlockTriangularBySig sig (M - α • 1))
    (hsoc₁ : Matrix.socleBlockSubmodule (K := K) sig ≤
      ((Ring.jacobson A₁).restrictScalars K).map A₁.val.toLinearMap) :
    ∃ e₁ : (Fin (∑ i, sig i) → K) ≃ₗ[K] (Fin (a + b + c) → K),
      A₁.map (Matrix.algEquivOfLinearEquiv e₁).toAlgHom ≤
        Matrix.threeLayerAmbientSubalgebra K a b c ∧
      Matrix.threeLayerSocleSubalgebra K a b c ≤
        A₁.map (Matrix.algEquivOfLinearEquiv e₁).toAlgHom := by
  subst hr; let σ := loewyThreeLayerEquiv sig ha0 hb0 hc0
  have hblk0 (i : Fin a) : (Matrix.blockOfSig sig (σ.symm (Matrix.threeLayerIn0 a b c i))).1 = 0 :=
    by simp [σ, loewyThreeLayerEquiv, in0_eq, Matrix.blockOfSig_blockIndexEquiv]
  have hblk1 (i : Fin b) : (Matrix.blockOfSig sig (σ.symm (Matrix.threeLayerIn1 a b c i))).1 = 1 :=
    by simp [σ, loewyThreeLayerEquiv, in1_eq, Matrix.blockOfSig_blockIndexEquiv]
  have hblk2 (i : Fin c) : (Matrix.blockOfSig sig (σ.symm (Matrix.threeLayerIn2 a b c i))).1 = 2 :=
    by simp [σ, loewyThreeLayerEquiv, in2_eq, Matrix.blockOfSig_blockIndexEquiv]
  let e₁ := LinearEquiv.funCongrLeft K K σ.symm
  refine ⟨e₁, fun M ⟨N, hN, hMN⟩ ↦ hMN ▸ ?_, Matrix.threeLayerSocleSubalgebra_le_iff.mpr fun S ↦ ?_⟩
  · obtain ⟨α, hstrict⟩ := hscalar N hN; let M' := Matrix.algEquivOfLinearEquiv e₁ N
    refine ⟨α, Matrix.threeLayerBlock10 M', Matrix.threeLayerBlock21 M',
      Matrix.threeLayerBlock20 M', ?_⟩
    have h0 (x y : Fin (a + b + c))
        (hxy : (Matrix.blockOfSig sig (σ.symm x)).1 ≤ (Matrix.blockOfSig sig (σ.symm y)).1) :
        M' x y = if x = y then α else 0 := by
      dsimp only [M', e₁]; rw [algEquiv_funCongrLeft_apply]
      have he := (Matrix.isStrictlyLowerBlockTriangularBySig_iff.mp hstrict)
        (show Matrix.blockOfSig sig (σ.symm x) ≤ Matrix.blockOfSig sig (σ.symm y) from hxy)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, sub_eq_zero] at he
      simpa [σ.symm.injective.eq_iff] using he
    change M' = Matrix.threeLayerMatrix a b c α _ _ _
    apply Matrix.threeLayer_mat_ext <;> intro i j
    · rw [h0 _ _ (by simp [hblk0])]; simp [Matrix.threeLayerIn0_inj]
    · rw [h0 _ _ (by simp [hblk0, hblk1]), Matrix.threeLayerMatrix_apply_01]; simp [in0_eq, in1_eq]
    · rw [h0 _ _ (by simp [hblk0, hblk2]), Matrix.threeLayerMatrix_apply_02]; simp [in0_eq, in2_eq]
    · rw [Matrix.threeLayerMatrix_apply_10]; rfl
    · rw [h0 _ _ (by simp [hblk1])]; simp [Matrix.threeLayerIn1_inj]
    · rw [h0 _ _ (by simp [hblk1, hblk2]), Matrix.threeLayerMatrix_apply_12]; simp [in1_eq, in2_eq]
    · rw [Matrix.threeLayerMatrix_apply_20]; rfl
    · rw [Matrix.threeLayerMatrix_apply_21]; rfl
    · rw [h0 _ _ (by simp [hblk2])]; simp [Matrix.threeLayerIn2_inj]
  · let N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K :=
      Matrix.of fun x y ↦ Matrix.threeLayerMatrix a b c 0 0 0 S (σ x) (σ y)
    have hN_soc : N ∈ Matrix.socleBlockSubmodule (K := K) sig := by
      rw [Matrix.mem_socleBlockSubmodule_iff]; intro x y hne; dsimp only [N, Matrix.of_apply] at hne
      obtain ⟨(i | i) | i, hxi⟩ := (Matrix.threeLayerEquiv a b c).surjective (σ x) <;>
        obtain ⟨(j | j) | j, hyj⟩ := (Matrix.threeLayerEquiv a b c).surjective (σ y)
      all_goals rw [← hxi, ← hyj] at hne; simp [Matrix.threeLayerMatrix_def] at hne
      rw [σ.injective (by simpa [in2_eq] using hxi.symm :
            σ x = σ (σ.symm (Matrix.threeLayerIn2 a b c i))),
          σ.injective (by simpa [in0_eq] using hyj.symm :
            σ y = σ (σ.symm (Matrix.threeLayerIn0 a b c j))), hblk2, hblk0]
      exact ⟨rfl, rfl⟩
    obtain ⟨R, -, hRN⟩ := hsoc₁ hN_soc; refine ⟨N, hRN ▸ R.2, ?_⟩
    ext i j; change Matrix.algEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K σ.symm) N i j = _
    rw [algEquiv_funCongrLeft_apply]; simp [N]

/-- Every realizable parameter type `(a, b, c; d)` has `1 ≤ a`, `1 ≤ b`, `1 ≤ c` and admits a
three-layer generator realization `Matrix.threeLayerGenSubalgebra A B`. -/
theorem exists_threeLayerGen_of_isRealizableParamType (h : IsRealizableParamType K a b c d) :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      ∃ (A : Fin d → Matrix (Fin b) (Fin a) K) (B : Fin d → Matrix (Fin c) (Fin b) K),
        Subalgebra.IsMaximalCommutative (Matrix.threeLayerGenSubalgebra A B) ∧
        (∀ i j, B i * A j = B j * A i) ∧ LinearIndependent K (fun i ↦ (A i, B i)) ∧
        (∃ coord : Matrix (Fin b) (Fin a) K →ₗ[K] (Fin d → K),
          ∀ v, coord (∑ k, v k • A k) = v) ∧
        (∀ i : Fin b, Pi.single i (1 : K) ∈
          Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) }) ∧
        (∀ i : Fin c, Pi.single i (1 : K) ∈
          Submodule.span K { (B k₁ * A k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) }) ∧
        Module.finrank K (reducedCentralizer A B) = d := by
  obtain ⟨A_orig, hmax, hloc, hbij, hdeg, hsig_all, hdim⟩ := h
  have hsig := hsig_all hdeg; have hcomm_orig : IsMulCommutative A_orig := hmax.1
  have ha0 : Subalgebra.loewySig A_orig (Fin.cast hdeg.symm 0) = a := by simpa using congrFun hsig 0
  have hb0 : Subalgebra.loewySig A_orig (Fin.cast hdeg.symm 1) = b := by simpa using congrFun hsig 1
  have hc0 : Subalgebra.loewySig A_orig (Fin.cast hdeg.symm 2) = c := by simpa using congrFun hsig 2
  have ha : 1 ≤ a := ha0 ▸ Subalgebra.one_le_loewySig A_orig (Fin.cast hdeg.symm 0)
  have hb : 1 ≤ b := hb0 ▸ Subalgebra.one_le_loewySig A_orig (Fin.cast hdeg.symm 1)
  have hc : 1 ≤ c := hc0 ▸ Subalgebra.one_le_loewySig A_orig (Fin.cast hdeg.symm 2)
  refine ⟨ha, hb, hc, ?_⟩
  have hbij' : open scoped IsMulCommutative in
      Function.Bijective (algebraMap K (IsLocalRing.ResidueField A_orig)) := hbij
  obtain ⟨e₀, hloewy, hscalar⟩ :=
    Subalgebra.exists_linearEquiv_isInLoewyForm_of_bijective A_orig hbij'
  let A₁ := A_orig.map (Matrix.algEquivOfLinearEquiv e₀).toAlgHom
  have hmax₁ :=
    (AlgEquiv.isMaximalCommutative_map_iff (Matrix.algEquivOfLinearEquiv e₀) A_orig).mpr hmax
  have := hmax₁.1; have := hloewy.isLocalRing
  have hsoc₁ : Matrix.socleBlockSubmodule (K := K) (Subalgebra.loewySig A_orig) ≤
      ((Ring.jacobson A₁).restrictScalars K).map A₁.val.toLinearMap := by
    open scoped IsMulCommutative in
    let ψ := IsLocalRing.ResidueField.mapAlgEquiv
      ((Matrix.algEquivOfLinearEquiv e₀).subalgebraMap A_orig)
    exact Subalgebra.socleBlockSubmodule_le_map_jacobson (by omega) hmax₁ hloewy
      ((RingHom.ext fun r ↦ (ψ.commutes r).symm :
        algebraMap K (IsLocalRing.ResidueField A₁) = ψ.toRingHom.comp (algebraMap K _)) ▸
        ψ.bijective.comp hbij')
  obtain ⟨e₁, hA₂_amb, hA₂_soc⟩ := threeLayer_amb_and_soc_of_loewy (Subalgebra.loewySig A_orig)
    hdeg ha0 hb0 hc0 A₁ hscalar hsoc₁
  let e := e₀.trans e₁; let A₂ := A_orig.map (Matrix.algEquivOfLinearEquiv e).toAlgHom
  have hmap_eq : A₂ = A₁.map (Matrix.algEquivOfLinearEquiv e₁).toAlgHom := by
    dsimp only [A₂, A₁]; rw [Subalgebra.map_map]; congr 1; apply AlgHom.ext; intro M; ext i j
    have h1 := congrFun (Matrix.algEquivOfLinearEquiv_mulVec e M (e.symm (Pi.single j 1))) i
    have h2 := congrFun (Matrix.algEquivOfLinearEquiv_mulVec e₁
      (Matrix.algEquivOfLinearEquiv e₀ M) (e₁.symm (Pi.single j 1))) i
    rw [e.apply_symm_apply, Matrix.mulVec_single_one] at h1
    rw [e₁.apply_symm_apply, Matrix.mulVec_single_one,
      ← (e₁.injective (by simp [e]) : e₀ (e.symm (Pi.single j 1)) = e₁.symm (Pi.single j 1)),
      Matrix.algEquivOfLinearEquiv_mulVec] at h2
    exact h1.trans h2.symm
  rw [← hmap_eq] at hA₂_amb hA₂_soc
  have hmax₂ :=
    (AlgEquiv.isMaximalCommutative_map_iff (Matrix.algEquivOfLinearEquiv e) A_orig).mpr hmax
  have := hmax₂.1
  have hdimA₂ : Module.finrank K A₂ = 1 + a * c + d :=
    ((Matrix.algEquivOfLinearEquiv e).subalgebraMap A_orig).toLinearEquiv.finrank_eq.symm.trans hdim
  have hdeg₂ : Subalgebra.nilpotencyDegree A₂ = 3 :=
    (Subalgebra.nilpotencyDegree_map_algEquivOfLinearEquiv A_orig e).trans hdeg
  have hsig₂ : (fun i : Fin 3 ↦ Subalgebra.loewySig A₂ (Fin.cast hdeg₂.symm i)) = ![a, b, c] := by
    ext i; simpa using (Subalgebra.loewySig_map_algEquivOfLinearEquiv A_orig e
      (Fin.cast hdeg₂.symm i)).trans (congrFun hsig i)
  let Mid : Submodule K (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) :=
    { carrier := { p | Matrix.threeLayerMatrix a b c 0 p.1 p.2 0 ∈ A₂ },
      add_mem' := fun hx hy ↦ by simpa using A₂.add_mem hx hy, zero_mem' := by simp,
      smul_mem' := fun r _ hx ↦ by simpa using A₂.smul_mem hx r }
  let eSplit : (K × Mid × Matrix (Fin c) (Fin a) K) ≃ₗ[K] A₂ :=
    { toFun := fun x ↦ ⟨Matrix.threeLayerMatrix a b c x.1 x.2.1.1.1 x.2.1.1.2 x.2.2, by
        simpa using A₂.add_mem (A₂.add_mem (hA₂_soc ⟨x.1, 0, rfl⟩) x.2.1.2)
          (hA₂_soc ⟨0, x.2.2, rfl⟩)⟩
      invFun := fun M ↦ ⟨M.1 ⟨0, by omega⟩ ⟨0, by omega⟩,
        ⟨(Matrix.threeLayerBlock10 M.1, Matrix.threeLayerBlock21 M.1), by
          obtain ⟨α', _, _, S', hM⟩ := hA₂_amb M.2
          have hsub := A₂.sub_mem M.2 (hA₂_soc ⟨α', S', rfl⟩)
          rw [hM] at hsub; simpa [Mid, hM] using hsub⟩, Matrix.threeLayerBlock20 M.1⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext <;> simp [Matrix.threeLayerMatrix_apply_diag]
      right_inv := fun ⟨_, hM⟩ ↦ by
        obtain ⟨_, _, _, _, hM_eq⟩ := hA₂_amb hM; apply Subtype.ext; dsimp; rw [hM_eq]; simp
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hdimMid : Module.finrank K Mid = d := by
    have hf := eSplit.finrank_eq; rw [finrank_prod_socle, hdimA₂] at hf; omega
  let bMid := (Module.finBasis K Mid).reindex (finCongr hdimMid)
  let A : Fin d → Matrix (Fin b) (Fin a) K := fun i ↦ (bMid i).1.1
  let B : Fin d → Matrix (Fin c) (Fin b) K := fun i ↦ (bMid i).1.2
  have hA₂_eq : A₂ = Matrix.threeLayerGenSubalgebra A B := by
    apply eq_threeLayerGenSubalgebra_of_basis hA₂_soc (fun i ↦ (bMid i).2)
    intro M hM; obtain ⟨α, U, V, S, rfl⟩ := hA₂_amb hM
    let p : Mid := ⟨(U, V), by simpa [Mid] using A₂.sub_mem hM (hA₂_soc ⟨α, S, rfl⟩)⟩
    have hp : (∑ k, bMid.repr p k • (bMid k).1) = (U, V) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bMid.sum_repr p)
    refine ⟨α, fun k ↦ bMid.repr p k, S, ?_⟩
    rw [show ∑ k, bMid.repr p k • A k = U by simpa [A, Prod.fst_sum] using congrArg Prod.fst hp,
      show ∑ k, bMid.repr p k • B k = V by simpa [B, Prod.snd_sum] using congrArg Prod.snd hp]
  have hcommAB : ∀ i j, B i * A j = B j * A i := fun i j ↦ by
    have h := setLike_mul_comm (show Matrix.threeLayerMatrix a b c 0 (A i) (B i) 0 ∈ A₂ from
      (bMid i).2) (show Matrix.threeLayerMatrix a b c 0 (A j) (B j) 0 ∈ A₂ from (bMid j).2)
    simp only [Matrix.threeLayerMatrix_mul, zero_mul, zero_smul, add_zero] at h
    simpa using congrArg Matrix.threeLayerBlock20 h
  have hlinAB : LinearIndependent K (fun i ↦ (A i, B i)) :=
    Fintype.linearIndependent_iff.mpr fun v hv ↦ Fintype.linearIndependent_iff.mp
      bMid.linearIndependent v (Subtype.ext (by simpa [A, B] using hv))
  have hdegG : Subalgebra.nilpotencyDegree (Matrix.threeLayerGenSubalgebra A B) = 3 :=
    hA₂_eq ▸ hdeg₂
  have hsigG : (fun i : Fin 3 ↦ Subalgebra.loewySig (Matrix.threeLayerGenSubalgebra A B)
      (Fin.cast hdegG.symm i)) = ![a, b, c] := by
    have hEq (X Y : Subalgebra K (Matrix (Fin (a + b + c)) (Fin (a + b + c)) K)) (hXY : X = Y)
        (hX : Subalgebra.nilpotencyDegree X = 3) (hY : Subalgebra.nilpotencyDegree Y = 3)
        (i : Fin 3) :
        Subalgebra.loewySig X (Fin.cast hX.symm i) =
          Subalgebra.loewySig Y (Fin.cast hY.symm i) := by subst hXY; rfl
    ext i; rw [hEq _ A₂ hA₂_eq.symm hdegG hdeg₂ i]; exact congrFun hsig₂ i
  obtain ⟨hspanW, hspanZ⟩ := span_threeLayer_of_loewy ha hc hcommAB hdegG hsigG
  exact ⟨A, B, hA₂_eq ▸ hmax₂, hcommAB, hlinAB,
    exists_coord_of_linearIndependent hcommAB hlinAB hspanW, hspanW, hspanZ,
    (isMaximalCommutative_threeLayerGen_iff ha hc hcommAB hlinAB hspanW).mp (hA₂_eq ▸ hmax₂)⟩

end RealizableParamType

/-! ### 4. Master Integer Right-Inverse Certificate Criterion -/

section IntCertificate

/-- Kernel-friendly structural-recursion quotient and remainder `(n / m, n % m)` for `decide`. -/
@[expose] def natDivModAux (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := natDivModAux m n
    if p.2 + 1 < m then (p.1, p.2 + 1) else (p.1 + 1, 0)

/-- For `0 < m`, `natDivModAux m n = (n / m, n % m)`. -/
theorem natDivModAux_eq {m : ℕ} (hm : 0 < m) (n : ℕ) : natDivModAux m n = (n / m, n % m) := by
  induction n with
  | zero => simp [natDivModAux]
  | succ n ih =>
    simp only [natDivModAux, ih]; have := Nat.mod_lt n hm; have := Nat.div_add_mod n m
    split_ifs with h
    · have h1 : n + 1 = m * (n / m) + (n % m + 1) := by omega
      exact Prod.ext (by rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt h, add_zero])
        (by rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h])
    · have h1 : n + 1 = m * (n / m + 1) := by rw [mul_add, mul_one]; omega
      exact Prod.ext (by rw [h1, Nat.mul_div_right _ hm]) (by rw [h1, Nat.mul_mod_right])

/-- Canonical index equivalence `(Fin b × Fin a) ⊕ (Fin c × Fin b) ≃ Fin (b * a + c * b)`. -/
@[expose] def reducedCentralizerDomEquiv (a b c : ℕ) :
    (Fin b × Fin a) ⊕ (Fin c × Fin b) ≃ Fin (b * a + c * b) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Square `d × d` integer coordinate matrix `(A_m (coordIdx k))_{k, m}`. -/
@[expose] def intCoordMatrix {a b d : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (coordIdx : Fin d → Fin b × Fin a) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun k m ↦ A m (coordIdx k).1 (coordIdx k).2

/-- Square `b × b` integer column matrix with columns `A_i e_j` for `(i, j) = W_pairs col`. -/
@[expose] def intWSpanMatrix {a b d : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (W_pairs : Fin b → Fin d × Fin a) : Matrix (Fin b) (Fin b) ℤ :=
  Matrix.of fun row col ↦ A (W_pairs col).1 row (W_pairs col).2

/-- Square `c × c` integer column matrix with columns `(B_{i₁} A_{i₂}) e_j`. -/
@[expose] def intZSpanMatrix {a b c d : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (Z_triples : Fin c → Fin d × Fin d × Fin a) :
    Matrix (Fin c) (Fin c) ℤ :=
  Matrix.of fun row col ↦ (B (Z_triples col).1 * A (Z_triples col).2.1) row (Z_triples col).2.2

/-- Kernel-computable integer row-submatrix of `reducedCentralizerMap A B` selected by `psiRows`,
with columns in `reducedCentralizerDomEquiv a b c` order (fast under `by decide`). -/
@[expose] def intReducedCentralizerSubmatrix {a b c d m : ℕ}
    (A : Fin d → Matrix (Fin b) (Fin a) ℤ) (B : Fin d → Matrix (Fin c) (Fin b) ℤ)
    (psiRows : Fin m → Fin d × Fin c × Fin a) : Matrix (Fin m) (Fin (b * a + c * b)) ℤ :=
  Matrix.of fun r col ↦
    let (k, i, j) := psiRows r
    if h : col.1 < b * a then
      have ha : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
      let p := natDivModAux a col.1
      let pRow : Fin b := ⟨p.1, by
        dsimp only [p]; rw [natDivModAux_eq ha col.1]; exact (Nat.div_lt_iff_lt_mul ha).mpr h⟩
      if p.2 = j.1 then -B k i pRow else 0
    else
      let q := col.1 - b * a
      have hq : q < c * b := by omega
      have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
      let p := natDivModAux b q
      let sCol : Fin b := ⟨p.2, by
        dsimp only [p]; rw [natDivModAux_eq hb q]; exact Nat.mod_lt q hb⟩
      if p.1 = i.1 then A k sCol j else 0

private lemma intSub_inl {a b c d m : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (psiRows : Fin m → Fin d × Fin c × Fin a)
    (r : Fin m) (pRow : Fin b) (pCol : Fin a) :
    intReducedCentralizerSubmatrix A B psiRows r
        (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))) =
      if pCol = (psiRows r).2.2 then -B (psiRows r).1 (psiRows r).2.1 pRow else 0 := by
  have ha : 0 < a := Nat.zero_lt_of_lt pCol.2
  have hlt : (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))).1 < b * a :=
    (finProdFinEquiv (pRow, pCol)).isLt
  have hp : natDivModAux a (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))).1 =
      (pRow.1, pCol.1) := by
    have hval : (reducedCentralizerDomEquiv a b c (.inl (pRow, pCol))).1 = a * pRow.1 + pCol.1 := by
      simp only [reducedCentralizerDomEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk]; ring
    rw [natDivModAux_eq ha, hval, Nat.mul_add_div ha, Nat.div_eq_of_lt pCol.2, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt pCol.2]
  simp only [intReducedCentralizerSubmatrix, Matrix.of_apply, dite_eq_left hlt]
  rw [show (⟨(natDivModAux a _).1, _⟩ : Fin b) = pRow from Fin.ext (by dsimp; rw [hp])]
  simp [hp, Fin.ext_iff]

private lemma intSub_inr {a b c d m : ℕ} (A : Fin d → Matrix (Fin b) (Fin a) ℤ)
    (B : Fin d → Matrix (Fin c) (Fin b) ℤ) (psiRows : Fin m → Fin d × Fin c × Fin a)
    (r : Fin m) (sRow : Fin c) (sCol : Fin b) :
    intReducedCentralizerSubmatrix A B psiRows r
        (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))) =
      if sRow = (psiRows r).2.1 then A (psiRows r).1 sCol (psiRows r).2.2 else 0 := by
  have hb : 0 < b := Nat.zero_lt_of_lt sCol.2
  have hval : (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 =
      b * a + (b * sRow.1 + sCol.1) := by
    simp only [reducedCentralizerDomEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd, finProdFinEquiv, Equiv.coe_fn_mk]; ring
  have hnot : ¬ (reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 < b * a := by omega
  have hp : natDivModAux b ((reducedCentralizerDomEquiv a b c (.inr (sRow, sCol))).1 - b * a) =
      (sRow.1, sCol.1) := by
    rw [natDivModAux_eq hb, show _ - b * a = b * sRow.1 + sCol.1 by omega,
      Nat.mul_add_div hb, Nat.div_eq_of_lt sCol.2, add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt sCol.2]
  simp only [intReducedCentralizerSubmatrix, Matrix.of_apply, dite_eq_right hnot]
  rw [show (⟨(natDivModAux b _).2, _⟩ : Fin b) = sCol from Fin.ext (by dsimp; rw [hp])]
  simp [hp, Fin.ext_iff]

variable {K : Type*} [Field K] {a b c d : ℕ}

private lemma int_cast_mul_right_inv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)
    (R : Matrix (Fin n) (Fin m) ℤ) (c₀ : ℤ)
    (hcert : M * R = c₀ • (1 : Matrix (Fin m) (Fin m) ℤ)) (hc₀ : (c₀ : K) ≠ 0) :
    M.map (Int.castRingHom K) * ((c₀ : K)⁻¹ • R.map (Int.castRingHom K)) = 1 := by
  have hmap : M.map (Int.castRingHom K) * R.map (Int.castRingHom K) =
      (c₀ : K) • (1 : Matrix (Fin m) (Fin m) K) := by
    rw [← Matrix.map_mul, hcert]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_intCast,
      mul_ite, mul_one, mul_zero]; split_ifs <;> simp
  rw [Matrix.mul_smul, hmap, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

private lemma mem_span_single_of_right_inv {m : ℕ} {S : Set (Fin m → K)}
    (M : Matrix (Fin m) (Fin m) ℤ) (R : Matrix (Fin m) (Fin m) ℤ) (c₀ : ℤ)
    (hcert : M * R = c₀ • 1) (hc₀ : (c₀ : K) ≠ 0)
    (hcol : ∀ col : Fin m, (fun row ↦ (Int.castRingHom K) (M row col)) ∈ S) (i : Fin m) :
    Pi.single i (1 : K) ∈ Submodule.span K S := by
  have hrinv := int_cast_mul_right_inv (K := K) M R c₀ hcert hc₀
  let R' : Matrix (Fin m) (Fin m) K := (c₀ : K)⁻¹ • R.map (Int.castRingHom K)
  have hvec : Pi.single i (1 : K) =
      ∑ col : Fin m, R' col i • (fun row ↦ (Int.castRingHom K) (M row col)) := by
    ext row; have hri := congrFun (congrFun hrinv row) i
    simpa [R', Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply, Pi.single_apply, eq_comm,
      mul_comm] using hri.symm
  exact hvec ▸ Submodule.sum_mem _ fun col _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
    (hcol col))

/-- **Master integer certificate for `IsRealizableParamType`.** If integer generators `A, B`
commute and admit integer right-inverse certificates for coordinate extraction, `W`-spanning,
`Z`-spanning, and `b * (a + c) - d` independent rows of `reducedCentralizerMap`, then
`(a, b, c; d)` is realizable over every field `K` in which `cA, cW, cZ, cPsi ≠ 0`. -/
theorem isRealizableParamType_of_int_certificate (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hd_le : d ≤ b * (a + c))
    (A : Fin d → Matrix (Fin b) (Fin a) ℤ) (B : Fin d → Matrix (Fin c) (Fin b) ℤ)
    (hcomm : ∀ i j, B i * A j = B j * A i)
    (coordIdx : Fin d → Fin b × Fin a) (R_coord : Matrix (Fin d) (Fin d) ℤ) (cA : ℤ)
    (hcoord_cert : intCoordMatrix A coordIdx * R_coord = cA • 1)
    (W_pairs : Fin b → Fin d × Fin a) (R_W : Matrix (Fin b) (Fin b) ℤ) (cW : ℤ)
    (hW_cert : intWSpanMatrix A W_pairs * R_W = cW • 1)
    (Z_triples : Fin c → Fin d × Fin d × Fin a) (R_Z : Matrix (Fin c) (Fin c) ℤ) (cZ : ℤ)
    (hZ_cert : intZSpanMatrix A B Z_triples * R_Z = cZ • 1)
    (psiRows : Fin (b * (a + c) - d) → Fin d × Fin c × Fin a)
    (R_Psi : Matrix (Fin (b * a + c * b)) (Fin (b * (a + c) - d)) ℤ) (cPsi : ℤ)
    (hPsi_cert : intReducedCentralizerSubmatrix A B psiRows * R_Psi = cPsi • 1)
    (hcA : (cA : K) ≠ 0) (hcW : (cW : K) ≠ 0) (hcZ : (cZ : K) ≠ 0) (hcPsi : (cPsi : K) ≠ 0) :
    IsRealizableParamType K a b c d := by
  let AK : Fin d → Matrix (Fin b) (Fin a) K := fun i ↦ (A i).map (Int.castRingHom K)
  let BK : Fin d → Matrix (Fin c) (Fin b) K := fun i ↦ (B i).map (Int.castRingHom K)
  have hcommK : ∀ i j, BK i * AK j = BK j * AK i := fun i j ↦ by
    dsimp only [AK, BK]; rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm i j]
  have hlinK : LinearIndependent K (fun i ↦ (AK i, BK i)) := by
    let Mc := (intCoordMatrix A coordIdx).map (Int.castRingHom K)
    let Rc := (cA : K)⁻¹ • R_coord.map (Int.castRingHom K)
    have hrinv : Mc * Rc = 1 :=
      int_cast_mul_right_inv (intCoordMatrix A coordIdx) R_coord cA hcoord_cert hcA
    have hinv := Matrix.nonsing_inv_mul Mc
      (isUnit_iff_exists_inv.mpr ⟨Rc.det, by rw [← Matrix.det_mul, hrinv, Matrix.det_one]⟩)
    rw [Fintype.linearIndependent_iff]; intro v hv
    have hvA : ∑ m, v m • AK m = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hv
    have hMv : Mc *ᵥ v = 0 := by
      ext k; have hk := congrFun (congrFun hvA (coordIdx k).1) (coordIdx k).2
      simpa [Mc, intCoordMatrix, AK, Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm] using hk
    have hv0 : v = 0 := by
      rw [← Matrix.one_mulVec v, ← hinv, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero]
    exact fun i ↦ congrFun hv0 i
  have hspanWK : ∀ i : Fin b, Pi.single i (1 : K) ∈
      Submodule.span K { AK k *ᵥ v | (k : Fin d) (v : Fin a → K) } :=
    mem_span_single_of_right_inv (intWSpanMatrix A W_pairs) R_W cW hW_cert hcW fun col ↦
      ⟨(W_pairs col).1, Pi.single (W_pairs col).2 1, by ext row; simp [intWSpanMatrix, AK]⟩
  have hspanZK : ∀ i : Fin c, Pi.single i (1 : K) ∈
      Submodule.span K { (BK k₁ * AK k₂) *ᵥ v | (k₁ : Fin d) (k₂ : Fin d) (v : Fin a → K) } :=
    mem_span_single_of_right_inv (intZSpanMatrix A B Z_triples) R_Z cZ hZ_cert hcZ fun col ↦
      ⟨(Z_triples col).1, (Z_triples col).2.1, Pi.single (Z_triples col).2.2 1, by
        ext row; simp only [intZSpanMatrix, Matrix.of_apply, Matrix.mulVec_single_one,
          Matrix.col_apply, AK, BK, ← Matrix.map_mul, Matrix.map_apply]⟩
  have hdimRed : Module.finrank K (reducedCentralizer AK BK) = d := by
    have hge := le_finrank_reducedCentralizer_of_linearIndependent hcommK hlinK
    let φ : (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) →ₗ[K]
        (Fin (b * (a + c) - d) → K) :=
      { toFun := fun p r ↦
          (reducedCentralizerMap AK BK p (psiRows r).1) (psiRows r).2.1 (psiRows r).2.2
        map_add' := fun _ _ ↦ by ext r; simp only [map_add, Pi.add_apply, Matrix.add_apply]
        map_smul' := fun _ _ ↦ by
          ext k; simp only [map_smul, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply] }
    have hle_ker : reducedCentralizer AK BK ≤ LinearMap.ker φ := fun p hp ↦ by
      rw [LinearMap.mem_ker]; ext r
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, reducedCentralizerMap_apply,
        mem_reducedCentralizer_iff.mp hp, sub_self, Matrix.zero_apply, Pi.zero_apply]
    let eDom : (Fin (b * a + c * b) → K) →
        (Matrix (Fin b) (Fin a) K × Matrix (Fin c) (Fin b) K) := fun v ↦
      (Matrix.of fun r j ↦ v (reducedCentralizerDomEquiv a b c (.inl (r, j))),
       Matrix.of fun r j ↦ v (reducedCentralizerDomEquiv a b c (.inr (r, j))))
    have hφ_eq (v : Fin (b * a + c * b) → K) :
        φ (eDom v) =
          (intReducedCentralizerSubmatrix A B psiRows).map (Int.castRingHom K) *ᵥ v := by
      ext r; rcases hrow : psiRows r with ⟨k, i, j⟩
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (reducedCentralizerDomEquiv a b c),
        Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [φ, reducedCentralizerMap_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.map_apply, intSub_inl, intSub_inr, hrow, LinearMap.coe_mk, AddHom.coe_mk, eDom,
        Matrix.of_apply, apply_ite (Int.castRingHom K), map_neg, map_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      have hS : ∑ x : Fin c, ∑ t : Fin b, (if x = i then (Int.castRingHom K) (A k t j) *
            v (reducedCentralizerDomEquiv a b c (.inr (x, t))) else 0) =
          ∑ t : Fin b, v (reducedCentralizerDomEquiv a b c (.inr (i, t))) * AK k t j := by
        rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx]) (by simp)]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [AK, mul_comm]
      rw [hS, sub_eq_neg_add]; rfl
    have hφ_surj : Function.Surjective φ := fun w ↦
      ⟨eDom (((cPsi : K)⁻¹ • R_Psi.map (Int.castRingHom K)) *ᵥ w), by
        rw [hφ_eq, Matrix.mulVec_mulVec,
          int_cast_mul_right_inv _ R_Psi cPsi hPsi_cert hcPsi, Matrix.one_mulVec]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_fin_fun, finrank_dom_red]
      at hrn
    have := Submodule.finrank_mono hle_ker; omega
  exact isRealizableParamType_of_threeLayerGen ha hc hcommK hlinK hspanWK hspanZK hdimRed

end IntCertificate

/-! ### 5. One-Dimensional Middle Extension and Witness -/

section MiddleExtension
variable {K : Type*} [Field K] {a b c d : ℕ}

private theorem middle_extension_one (h : IsRealizableParamType K a b c d) :
    IsRealizableParamType K a (b + 1) c (d + 1) := by
  obtain ⟨ha, -, hc, A, B, -, hcomm, hlin, -, hspanW, hspanZ, hdimRed⟩ :=
    exists_threeLayerGen_of_isRealizableParamType h
  let i₀ : Fin a := ⟨0, ha⟩; let k₀ : Fin c := ⟨0, hc⟩
  let α : Matrix (Fin 1) (Fin a) K := Matrix.single 0 i₀ 1
  let β : Matrix (Fin c) (Fin 1) K := Matrix.single k₀ 0 1
  let A' : Fin (d + 1) → Matrix (Fin (b + 1)) (Fin a) K :=
    Fin.snoc (fun k ↦ Matrix.threeLayerFromRows (A k) 0) (Matrix.threeLayerFromRows 0 α)
  let B' : Fin (d + 1) → Matrix (Fin c) (Fin (b + 1)) K :=
    Fin.snoc (fun k ↦ Matrix.threeLayerFromCols (B k) 0) (Matrix.threeLayerFromCols 0 β)
  have hcomm' : ∀ i j, B' i * A' j = B' j * A' i := fun i j ↦ by
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
      simp [A', B', hcomm]
  have hlin' : LinearIndependent K (fun i ↦ (A' i, B' i)) := by
    rw [Fintype.linearIndependent_iff]; intro v hv
    have hlast : v (Fin.last d) = 0 := by
      have h0 := congrFun (congrFun (congrArg Prod.fst hv) (Fin.natAdd b 0)) i₀
      rw [Prod.fst_sum, Fin.sum_univ_castSucc] at h0
      simpa [A', α, Matrix.sum_apply, Matrix.single_apply] using h0
    have hv_old : ∑ k : Fin d, v (Fin.castSucc k) • (A k, B k) = 0 := by
      rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hv
      refine Prod.ext (by ext r j; have h1 := congrFun (congrFun (congrArg Prod.fst hv)
        (Fin.castAdd 1 r)) j; rw [Prod.fst_sum] at h1 ⊢; simpa [A', Matrix.sum_apply] using h1)
        (by ext r j; have h2 := congrFun (congrFun (congrArg Prod.snd hv) r) (Fin.castAdd 1 j)
            rw [Prod.snd_sum] at h2 ⊢; simpa [B', Matrix.sum_apply] using h2)
    exact Fin.lastCases hlast
      (Fintype.linearIndependent_iff.mp hlin (fun k ↦ v (Fin.castSucc k)) hv_old)
  have hspanW' : ∀ i : Fin (b + 1), Pi.single i (1 : K) ∈
      Submodule.span K { A' k *ᵥ v | (k : Fin (d + 1)) (v : Fin a → K) } := by
    let padW : (Fin b → K) →ₗ[K] (Fin (b + 1) → K) :=
      { toFun := fun u r ↦ (finSumFinEquiv.symm r).elim u (fun _ ↦ 0)
        map_add' := fun _ _ ↦ by ext r; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r <;> simp
        map_smul' := fun _ _ ↦ by
          ext r; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r <;> simp }
    have hpad_le : Submodule.span K { A k *ᵥ v | (k : Fin d) (v : Fin a → K) } ≤
        (Submodule.span K { A' k *ᵥ v | (k : Fin (d + 1)) (v : Fin a → K) }).comap padW :=
      Submodule.span_le.mpr fun _ ⟨k, v, hx⟩ ↦ hx ▸ by
        have hvec : padW (A k *ᵥ v) = A' (Fin.castSucc k) *ᵥ v := by
          ext r; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r <;>
            simp [padW, A', Matrix.mulVec, dotProduct]
        rw [SetLike.mem_coe, Submodule.mem_comap, hvec]
        exact Submodule.subset_span ⟨Fin.castSucc k, v, rfl⟩
    intro i; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · have hsingle : Pi.single (finSumFinEquiv (.inl i)) (1 : K) = padW (Pi.single i 1) := by
        ext r; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r
        · simp [padW, Pi.single_apply]
        · have : Fin.natAdd b r ≠ Fin.castAdd 1 i := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [padW, this]
      exact hsingle ▸ hpad_le (hspanW i)
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hvec : A' (Fin.last d) *ᵥ Pi.single i₀ (1 : K) =
          Pi.single (finSumFinEquiv (.inr 0)) (1 : K) := by
        ext r; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r
        · have : Fin.castAdd 1 r ≠ Fin.natAdd b 0 := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [A', Matrix.mulVec, dotProduct, Pi.single_apply, this]
        · obtain rfl : r = 0 := Subsingleton.elim r 0
          simp [A', α, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact hvec ▸ Submodule.subset_span ⟨Fin.last d, Pi.single i₀ 1, rfl⟩
  have hspanZ' : ∀ i : Fin c, Pi.single i (1 : K) ∈
      Submodule.span K { (B' k₁ * A' k₂) *ᵥ v |
        (k₁ : Fin (d + 1)) (k₂ : Fin (d + 1)) (v : Fin a → K) } := fun i ↦
    Submodule.span_mono (by
      rintro _ ⟨k₁, k₂, v, rfl⟩; exact ⟨Fin.castSucc k₁, Fin.castSucc k₂, v, by simp [A', B']⟩)
      (hspanZ i)
  have hdimRed' : Module.finrank K (reducedCentralizer A' B') = d + 1 := by
    have hsplitR (P : Matrix (Fin (b + 1)) (Fin a) K) :
        P = Matrix.threeLayerFromRows (Matrix.of fun r j ↦ P (Fin.castAdd 1 r) j)
          (Matrix.of fun r j ↦ P (Fin.natAdd b r) j) := by
      ext r j; obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective r <;> simp
    have hsplitC (S : Matrix (Fin c) (Fin (b + 1)) K) :
        S = Matrix.threeLayerFromCols (Matrix.of fun r j ↦ S r (Fin.castAdd 1 j))
          (Matrix.of fun r j ↦ S r (Fin.natAdd b j)) := by
      ext r j; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp
    let eRed : (reducedCentralizer A B × K) ≃ₗ[K] reducedCentralizer A' B' :=
      { toFun := fun x ↦ ⟨(Matrix.threeLayerFromRows x.1.1.1 (x.2 • α),
            Matrix.threeLayerFromCols x.1.1.2 (x.2 • β)),
          mem_reducedCentralizer_iff.mpr (Fin.lastCases
            (by simp [A', B', Matrix.smul_mul, Matrix.mul_smul])
            (fun k ↦ by simp [A', B', mem_reducedCentralizer_iff.mp x.1.2 k]))⟩
        invFun := fun y ↦
          (⟨(Matrix.of fun r j ↦ y.1.1 (Fin.castAdd 1 r) j,
             Matrix.of fun r j ↦ y.1.2 r (Fin.castAdd 1 j)),
            mem_reducedCentralizer_iff.mpr fun k ↦ by
              have h := mem_reducedCentralizer_iff.mp y.2 (Fin.castSucc k)
              rw [hsplitR y.1.1, hsplitC y.1.2] at h; simpa [A', B'] using h⟩,
           y.1.1 (Fin.natAdd b 0) i₀)
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext r j <;> simp [α]
        right_inv := fun ⟨⟨P, S⟩, hPS⟩ ↦ by
          have hlast := mem_reducedCentralizer_iff.mp hPS (Fin.last d)
          rw [hsplitR P, hsplitC S] at hlast; simp only [A', B', Fin.snoc_last,
            Matrix.threeLayerFromCols_mul_threeLayerFromRows, Matrix.zero_mul, Matrix.mul_zero,
            zero_add] at hlast
          have hEntry (r : Fin c) (j : Fin a) :
              (if i₀ = j then S r (Fin.natAdd b 0) else 0) =
                if k₀ = r then P (Fin.natAdd b 0) j else 0 := by
            have := congrFun (congrFun hlast r) j
            simpa [Matrix.mul_apply, α, β, Matrix.single_apply] using this
          apply Subtype.ext; refine Prod.ext ?_ ?_ <;> dsimp only
          · conv_rhs => rw [hsplitR P]
            congr 1; ext r j; obtain rfl : r = 0 := Subsingleton.elim r 0
            have hj := hEntry k₀ j; simp only [↓reduceIte] at hj
            by_cases hji : i₀ = j
            · subst hji; simp [α]
            · simp [α, hji, ← hj]
          · conv_rhs => rw [hsplitC S]
            congr 1; ext r j; obtain rfl : j = 0 := Subsingleton.elim j 0
            have hr := hEntry r i₀; simp only [↓reduceIte] at hr
            by_cases hrk : k₀ = r
            · subst hrk; simp [β, hr]
            · simp [β, hrk, hr]
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp [add_smul]) (by simp [add_smul]))
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp [smul_smul]) (by simp [smul_smul])) }
    rw [← eRed.finrank_eq, Module.finrank_prod, hdimRed, Module.finrank_self]
  exact isRealizableParamType_of_threeLayerGen ha hc hcomm' hlin' hspanW' hspanZ' hdimRed'

/-- **Lemma.** If `(a, b, c; d)` is realizable over a field `K`,
then so is `(a, b + r, c; d + r)` for every natural number `r`. -/
theorem middle_extension (h : IsRealizableParamType K a b c d) (r : ℕ) :
    IsRealizableParamType K a (b + r) c (d + r) := by
  induction r with
  | zero => simpa using h
  | succ r ih => exact middle_extension_one ih

end MiddleExtension

/-- **Joint non-vacuity witness at `(1, 1, 1; 1)`.** Over any field `K`, the parameter type
`(1, 1, 1; 1)` is realizable via `isRealizableParamType_of_int_certificate` (`K[J_3]`). -/
theorem isRealizableParamType_one_one_one_one (K : Type*) [Field K] :
    IsRealizableParamType K 1 1 1 1 :=
  isRealizableParamType_of_int_certificate (a := 1) (b := 1) (c := 1) (d := 1)
    le_rfl le_rfl (by decide) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ rfl)
    (fun _ ↦ (0, 0)) 1 1 (by decide) (fun _ ↦ (0, 0)) 1 1 (by decide)
    (fun _ ↦ (0, 0, 0)) 1 1 (by decide)
    (fun _ ↦ (0, 0, 0)) (Matrix.of ![![0], ![1]]) 1 (by decide)
    (by simp) (by simp) (by simp) (by simp)

end Papers.arxiv_2605_01387

end
