module

public import Papers.arxiv_2611_11550.Defs
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.Analysis.Subadditive
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Faithful Modules, Multiplication Pairings, and Regularized Rank

This module formalizes Section 2 (`sec:faithful`) of `arXiv:2611.11550v1` (*Linear bound for
commuting matrix algebra II* by Caihua Luo, Xu Song, and Yilin Zeng, CC0 1.0), proved under
standard Lean axioms.

## Main Results

* `mem_range_of_ker_maxRank` (`lem:pencil`): the Flanders--Atkinson rank-pencil lemma.
* `cyclic_annIdeal_of_max` / `exists_cyclic_annIdeal` (`lem:cyclic`): maximal cyclic
  subspaces over an infinite field satisfy $JV \subseteq Rv$, $J(Rv) = 0$, and $J^2 = 0$.
* `maxPairingRank_le_two_mul_finrank_of_infinite` (`prop:preliminary`): over an infinite field,
  $g_{\mathbb{F}}(R) \le 2 \dim_{\mathbb{F}} V$.
* `isFaithfulAction_tensorProduct`, `pairingSpace_tensorProduct_map`, and
  `mul_le_maxPairingRank_tensorProduct` (`lem:faithfultensor`): faithfulness and pairing spaces
  under tensor products.
* `maxPairingRank_le_finrank_of_faithful`, `tendsto_regPairingRank`, `regPairingRank_eq_iSup`,
  `maxPairingRank_le_regPairingRank`, `regPairingRank_le_finrank_of_faithful`,
  `tendsto_regMaxRank`, and `regMaxRank_pairingSpace_eq` (`prop:faithfulregg`): extension to
  arbitrary fields via $\mathbb{F}(t)$ and convergence of regularized rank.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open scoped TensorProduct

/-! ### Maximal Rank Pencil Lemma (`lem:pencil`) -/

section Pencil

open Polynomial

/-- **Flanders--Atkinson rank-pencil lemma (`lem:pencil`)**: if $M$ has maximum rank in a
subspace $T \subseteq \mathrm{Hom}_F(U, W)$ over an infinite field $F$, then
$t(\ker M) \subseteq \mathrm{im}\, M$ for every $t \in T$. -/
theorem mem_range_of_ker_maxRank {F U W : Type*} [Field F] [Infinite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (T : Submodule F (U →ₗ[F] W)) {M : U →ₗ[F] W} (hM : M ∈ T)
    (hmax : Module.finrank F (LinearMap.range M) = maxRank T)
    {t : U →ₗ[F] W} (ht : t ∈ T) :
    (LinearMap.ker M).map t ≤ LinearMap.range M := by
  classical
  rintro _ ⟨u, hu, rfl⟩
  by_contra hnot
  set r := Module.finrank F (LinearMap.range M)
  let b : Module.Basis (Fin r) F (LinearMap.range M) := Module.finBasis F (LinearMap.range M)
  have hpre : ∀ i : Fin r, ∃ e : U, M e = (b i : W) := fun i ↦ (b i).2
  choose e he using hpre
  let uVec : Fin (r + 1) → U := Fin.snoc e u
  let wVec : Fin (r + 1) → W := Fin.snoc (fun i ↦ (b i : W)) (t u)
  have hli_b : LinearIndependent F (fun i : Fin r ↦ (b i : W)) := by
    have hcomp := (LinearMap.range M).subtype.linearIndependent_iff_of_injOn
      (Submodule.subtype_injective _).injOn |>.mpr b.linearIndependent
    simpa [Function.comp_def] using hcomp
  have hwVec_li : LinearIndependent F wVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ i : Fin r, c (Fin.castSucc i) • (b i : W)) + c (Fin.last r) • t u = 0 := by
      have hc' := hc
      rw [Fin.sum_univ_castSucc] at hc'
      simpa [wVec] using hc'
    have hc_last : c (Fin.last r) = 0 := by
      by_contra hne
      have htu : t u = (-(c (Fin.last r))⁻¹) •
          ∑ i : Fin r, c (Fin.castSucc i) • (b i : W) := by
        have h1 : c (Fin.last r) • t u = -∑ i : Fin r, c (Fin.castSucc i) • (b i : W) :=
          eq_neg_of_add_eq_zero_right hsum
        calc
          t u = (c (Fin.last r))⁻¹ • (c (Fin.last r) • t u) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (-(c (Fin.last r))⁻¹) • ∑ i : Fin r, c (Fin.castSucc i) • (b i : W) := by
            rw [h1, smul_neg, neg_smul]
      exact hnot (htu ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (b i).2))
    rw [hc_last, zero_smul, add_zero] at hsum
    exact Fin.lastCases hc_last
      (Fintype.linearIndependent_iff.mp hli_b (fun i ↦ c (Fin.castSucc i)) hsum)
  let S0 : Submodule F W := Submodule.span F (Set.range wVec)
  let b0 : Module.Basis (Fin (r + 1)) F S0 := Module.Basis.span hwVec_li
  obtain ⟨S1, hcompl⟩ := Submodule.exists_isCompl S0
  let proj : W →ₗ[F] S0 := Submodule.projectionOnto S0 S1 hcompl
  let L : W →ₗ[F] (Fin (r + 1) → F) := b0.equivFun.toLinearMap.comp proj
  have hLw : ∀ j : Fin (r + 1), L (wVec j) = Pi.single j 1 := by
    intro j
    have hmem : wVec j ∈ S0 := Submodule.subset_span ⟨j, rfl⟩
    have hproj : proj (wVec j) = ⟨wVec j, hmem⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hcompl hmem
    ext k
    change b0.equivFun (proj (wVec j)) k = (Pi.single j (1 : F) : Fin (r + 1) → F) k
    rw [hproj]
    have hb0 : (⟨wVec j, hmem⟩ : S0) = b0 j := (Module.Basis.span_apply hwVec_li j).symm
    rw [hb0, b0.equivFun_self, Pi.single_apply]; simp [eq_comm]
  have hLM_cast : ∀ j : Fin r, L (M (uVec (Fin.castSucc j))) = Pi.single (Fin.castSucc j) 1 := by
    intro j
    have hu_eq : uVec (Fin.castSucc j) = e j := by simp [uVec]
    have hw_eq : wVec (Fin.castSucc j) = (b j : W) := by simp [wVec]
    rw [hu_eq, he j, ← hw_eq, hLw]
  have hLM_last : M (uVec (Fin.last r)) = 0 := by
    have hu_last : uVec (Fin.last r) = u := by simp [uVec]
    rw [hu_last]
    exact LinearMap.mem_ker.mp hu
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) F[X] :=
    Matrix.of fun i j ↦
      Polynomial.C (L (M (uVec j)) i) + Polynomial.X * Polynomial.C (L (t (uVec j)) i)
  have hA_diag_cast : ∀ j : Fin r, (A (Fin.castSucc j) (Fin.castSucc j)).coeff 0 = 1 := by
    intro j
    simp [A, hLM_cast j]
  have hA_off_cast : ∀ i : Fin (r + 1), ∀ j : Fin r, i ≠ Fin.castSucc j →
      Polynomial.X ∣ A i (Fin.castSucc j) := by
    intro i j hij
    refine ⟨Polynomial.C (L (t (uVec (Fin.castSucc j))) i), ?_⟩
    simp [A, hLM_cast j, hij]
  have hA_last_col : ∀ i : Fin (r + 1), Polynomial.X ∣ A i (Fin.last r) := by
    intro i
    refine ⟨Polynomial.C (L (t (uVec (Fin.last r))) i), ?_⟩
    simp [A, hLM_last]
  have hA_last_entry : A (Fin.last r) (Fin.last r) = Polynomial.X := by
    have hLt : L (t (uVec (Fin.last r))) (Fin.last r) = 1 := by
      have hu_last : uVec (Fin.last r) = u := by simp [uVec]
      have hw_last : wVec (Fin.last r) = t u := by simp [wVec]
      rw [hu_last, ← hw_last, hLw (Fin.last r), Pi.single_eq_same]
    simp [A, hLM_last, hLt]
  have hdet_coeff : A.det.coeff 1 = 1 := by
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    have hperm_one :
        ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (r + 1))) •
            ∏ i : Fin (r + 1), A ((1 : Equiv.Perm (Fin (r + 1))) i) i)).coeff 1 = 1 := by
      simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [Fin.prod_univ_castSucc, hA_last_entry, Polynomial.coeff_mul_X,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      apply Finset.prod_eq_one
      intro j _
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact hA_diag_cast j
    have hperm_ne : ∀ σ : Equiv.Perm (Fin (r + 1)), σ ≠ 1 →
        ((Equiv.Perm.sign σ • ∏ i : Fin (r + 1), A (σ i) i)).coeff 1 = 0 := by
      intro σ hσ
      rw [AddMonoidAlgebra.coeff_smul_apply]
      suffices hzero : (∏ i : Fin (r + 1), A (σ i) i).coeff 1 = 0 by rw [hzero, smul_zero]
      have hex : ∃ j : Fin r, σ (Fin.castSucc j) ≠ Fin.castSucc j := by
        by_contra hall
        push Not at hall
        apply hσ
        refine Equiv.ext fun i ↦ Fin.lastCases ?_ (fun j ↦ hall j) i
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
        have hinj : σ (Fin.last r) = σ (Fin.castSucc j) := by rw [← hj, hall j]
        exact (Fin.castSucc_ne_last j).symm (σ.injective hinj)
      obtain ⟨j, hj⟩ := hex
      have hdvd_pair : Polynomial.X * Polynomial.X ∣
          A (σ (Fin.castSucc j)) (Fin.castSucc j) * A (σ (Fin.last r)) (Fin.last r) :=
        mul_dvd_mul (hA_off_cast (σ (Fin.castSucc j)) j hj) (hA_last_col (σ (Fin.last r)))
      have hdvd_prod : Polynomial.X * Polynomial.X ∣ ∏ i : Fin (r + 1), A (σ i) i := by
        refine dvd_trans hdvd_pair ?_
        have hmem1 : Fin.castSucc j ∈ (Finset.univ : Finset (Fin (r + 1))) := Finset.mem_univ _
        have hmem2 : Fin.last r ∈ Finset.univ.erase (Fin.castSucc j) :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2, ← mul_assoc]
        exact dvd_mul_right _ _
      obtain ⟨q, hq⟩ := hdvd_prod
      rw [hq, mul_assoc]
      simp [Polynomial.coeff_X_mul]
    rw [Finset.sum_eq_single 1]
    · exact hperm_one
    · intro σ _ hσ; exact hperm_ne σ hσ
    · simp
  have hdet_ne : A.det ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.coeff_zero] at hdet_coeff
    exact one_ne_zero hdet_coeff.symm
  have heval_ne : ∃ c : F, A.det.eval c ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hroots : ∀ c : F, c ∈ A.det.roots.toFinset := fun c ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdet_ne).mpr (hnone c))
    exact Infinite.not_finite (Finite.of_injective
      (fun c : F ↦ (⟨c, hroots c⟩ : A.det.roots.toFinset))
      fun _ _ h ↦ congr_arg Subtype.val h)
  obtain ⟨c, hc⟩ := heval_ne
  let Ac : Matrix (Fin (r + 1)) (Fin (r + 1)) F := A.map (Polynomial.evalRingHom c)
  have hAc_det : Ac.det ≠ 0 := by
    have hmap : Ac = (Polynomial.evalRingHom c).mapMatrix A := rfl
    rw [hmap, ← RingHom.map_det]
    simpa using hc
  have hAc_col : LinearIndependent F (fun j : Fin (r + 1) ↦ (fun i ↦ Ac i j)) := by
    have hinj : Function.Injective Ac.mulVec := Matrix.mulVec_injective_of_det_ne_zero hAc_det
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmv : Ac.mulVec v = 0 := by
      ext i
      have hi := congr_fun hv i
      change ∑ j : Fin (r + 1), Ac i j * v j = 0
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v _),
        Pi.zero_apply] using hi
    exact congr_fun (hinj (by rw [hmv, ← Matrix.mulVec_zero Ac]; rfl))
  have hAc_eq : ∀ j : Fin (r + 1), (fun i ↦ Ac i j) = L ((M + c • t) (uVec j)) := by
    intro j
    ext i
    change Polynomial.eval c (Polynomial.C (L (M (uVec j)) i) +
      Polynomial.X * Polynomial.C (L (t (uVec j)) i)) = L ((M + c • t) (uVec j)) i
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm c]
  have hli_map : LinearIndependent F (fun j : Fin (r + 1) ↦ (M + c • t) (uVec j)) := by
    have hli_L : LinearIndependent F (fun j : Fin (r + 1) ↦ L ((M + c • t) (uVec j))) := by
      convert hAc_col using 1
      ext j i
      exact (congr_fun (hAc_eq j) i).symm
    exact hli_L.of_comp L
  have hle_rank : r + 1 ≤ Module.finrank F (LinearMap.range (M + c • t)) := by
    let vRange : Fin (r + 1) → LinearMap.range (M + c • t) :=
      fun j ↦ ⟨(M + c • t) (uVec j), ⟨uVec j, rfl⟩⟩
    have hv_li : LinearIndependent F vRange :=
      ((LinearMap.range (M + c • t)).subtype.linearIndependent_iff_of_injOn
        (Submodule.subtype_injective _).injOn).mp hli_map
    have hcard := hv_li.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard
  have hle_max : Module.finrank F (LinearMap.range (M + c • t)) ≤ maxRank T :=
    le_maxRank (T.add_mem hM (T.smul_mem c ht))
  omega

end Pencil

/-! ### Maximal Cyclic Subspaces and Preliminary Bound (`lem:cyclic`, `prop:preliminary`) -/

section Cyclic

section EvalAt

variable (F R : Type*) {V : Type*} [Field F] [CommRing R] [Algebra F R]
variable [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]

/-- The $F$-linear evaluation map $\varepsilon_v : R \to V$ sending $r \mapsto r \cdot v$. -/
def evalAt (v : V) : R →ₗ[F] V :=
  (LinearMap.toSpanSingleton R V v).restrictScalars F

theorem evalAt_def (v : V) :
    evalAt F R v = (LinearMap.toSpanSingleton R V v).restrictScalars F := by rfl

@[simp, grind =]
theorem evalAt_apply (v : V) (r : R) : evalAt F R v r = r • v := by rfl

end EvalAt

/-- The annihilator ideal $\mathrm{Ann}_R(v) \subseteq R$ of $v \in V$. -/
def annIdeal (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (v : V) :
    Ideal R :=
  LinearMap.ker (LinearMap.toSpanSingleton R V v)

theorem annIdeal_def (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (v : V) :
    annIdeal R v = LinearMap.ker (LinearMap.toSpanSingleton R V v) := by rfl

@[simp, grind =]
theorem mem_annIdeal_iff {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (v : V) (r : R) : r ∈ annIdeal R v ↔ r • v = 0 := by rfl

private def evalAtHom (F R V : Type*) [Field F] [CommRing R] [Algebra F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V] :
    V →ₗ[F] (R →ₗ[F] V) where
  toFun := evalAt F R
  map_add' v w := by ext r; simp [smul_add]
  map_smul' c v := by ext r; exact smul_comm r c v

variable {F R : Type*} {V : Type*} [Field F] [CommRing R] [Algebra F R]
variable [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]

private theorem finrank_quot_annIdeal_eq (v : V) :
    Module.finrank F (R ⧸ annIdeal R v) =
      Module.finrank F (LinearMap.range (evalAt F R v)) := by
  let J := annIdeal R v
  have hker : J.restrictScalars F = LinearMap.ker (evalAt F R v) := by
    ext r
    change r ∈ J ↔ r • v = 0
    exact mem_annIdeal_iff v r
  have hquot : (R ⧸ J) ≃ₗ[F] (R ⧸ LinearMap.ker (evalAt F R v)) :=
    Submodule.quotEquivOfEq (J.restrictScalars F) (LinearMap.ker (evalAt F R v)) hker
  exact (hquot.trans (LinearMap.quotKerEquivRange (evalAt F R v))).finrank_eq

/-- **Maximal cyclic subspace lemma (`lem:cyclic`)** for an explicit maximizing vector $v \in V$.
If $\mathbb{F}$ is infinite, $R$ acts faithfully on $V$, and $v \in V$ maximizes
$\dim_{\mathbb{F}} Rv$, then $J = \mathrm{Ann}_R(v)$ satisfies $JV \subseteq Rv$,
$J(Rv) = 0$, $J^2 = 0$, and $\dim_{\mathbb{F}}(R/J) = \dim_{\mathbb{F}}(Rv)$. -/
theorem cyclic_annIdeal_of_max [Infinite F] [FiniteDimensional F R] [FiniteDimensional F V]
    (hfaith : IsFaithfulAction F R V) {v : V}
    (hmax : ∀ w : V, Module.finrank F (LinearMap.range (evalAt F R w)) ≤
      Module.finrank F (LinearMap.range (evalAt F R v))) :
    (∀ j ∈ annIdeal R v, ∀ w : V, j • w ∈ LinearMap.range (evalAt F R v)) ∧
      (∀ j ∈ annIdeal R v, ∀ r : R, j • (r • v) = 0) ∧
      annIdeal R v * annIdeal R v = ⊥ ∧
      Module.finrank F (R ⧸ annIdeal R v) =
        Module.finrank F (LinearMap.range (evalAt F R v)) := by
  let T : Submodule F (R →ₗ[F] V) := LinearMap.range (evalAtHom F R V)
  have hmaxT : Module.finrank F (LinearMap.range (evalAt F R v)) = maxRank T := by
    apply le_antisymm
    · exact le_maxRank ⟨v, rfl⟩
    · obtain ⟨s, ⟨w, rfl⟩, hs⟩ := exists_mem_finrank_eq_maxRank T
      rw [← hs]
      exact hmax w
  have hJV : ∀ j ∈ annIdeal R v, ∀ w : V, j • w ∈ LinearMap.range (evalAt F R v) := by
    intro j hj w
    have hmap := mem_range_of_ker_maxRank T ⟨v, rfl⟩ hmaxT (t := evalAt F R w) ⟨w, rfl⟩
    have hjker : j ∈ LinearMap.ker (evalAt F R v) := by
      rw [LinearMap.mem_ker, evalAt_apply]
      exact (mem_annIdeal_iff v j).mp hj
    exact hmap ⟨j, hjker, rfl⟩
  have hJRv : ∀ j ∈ annIdeal R v, ∀ r : R, j • (r • v) = 0 := by
    intro j hj r
    have hjv : j • v = 0 := (mem_annIdeal_iff v j).mp hj
    rw [← mul_smul, mul_comm, mul_smul, hjv, smul_zero]
  have hJsq : annIdeal R v * annIdeal R v = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro j₁ hj₁ j₂ hj₂
    rw [Submodule.mem_bot]
    refine (isFaithfulAction_iff.mp hfaith) (j₁ * j₂) fun w ↦ ?_
    obtain ⟨r, hr⟩ := hJV j₂ hj₂ w
    change r • v = j₂ • w at hr
    rw [mul_smul, ← hr]
    exact hJRv j₁ hj₁ r
  exact ⟨hJV, hJRv, hJsq, finrank_quot_annIdeal_eq v⟩

/-- **Existence form of `lem:cyclic`**: over an infinite field, there exists $v \in V$
maximizing $\dim_{\mathbb{F}}(Rv)$ such that $J = \mathrm{Ann}_R(v)$ satisfies
$JV \subseteq Rv$, $J(Rv) = 0$, $J^2 = 0$, and $\dim_{\mathbb{F}}(R/J) = \dim_{\mathbb{F}}(Rv)$. -/
theorem exists_cyclic_annIdeal [Infinite F] [FiniteDimensional F R] [FiniteDimensional F V]
    (hfaith : IsFaithfulAction F R V) :
    ∃ v : V,
      (∀ w : V, Module.finrank F (LinearMap.range (evalAt F R w)) ≤
        Module.finrank F (LinearMap.range (evalAt F R v))) ∧
      (∀ j ∈ annIdeal R v, ∀ w : V, j • w ∈ LinearMap.range (evalAt F R v)) ∧
      (∀ j ∈ annIdeal R v, ∀ r : R, j • (r • v) = 0) ∧
      annIdeal R v * annIdeal R v = ⊥ ∧
      Module.finrank F (R ⧸ annIdeal R v) =
        Module.finrank F (LinearMap.range (evalAt F R v)) := by
  let T : Submodule F (R →ₗ[F] V) := LinearMap.range (evalAtHom F R V)
  obtain ⟨M, ⟨v, rfl⟩, hmax⟩ := exists_mem_finrank_eq_maxRank T
  have hvmax : ∀ w : V, Module.finrank F (LinearMap.range (evalAt F R w)) ≤
      Module.finrank F (LinearMap.range (evalAt F R v)) := by
    intro w
    change Module.finrank F (LinearMap.range (evalAtHom F R V w)) ≤
      Module.finrank F (LinearMap.range (evalAtHom F R V v))
    rw [hmax]
    exact le_maxRank ⟨w, rfl⟩
  exact ⟨v, hvmax, cyclic_annIdeal_of_max hfaith hvmax⟩

/-- **Preliminary bound (`prop:preliminary`)**: if $\mathbb{F}$ is infinite and $R$ acts
faithfully on a finite-dimensional space $V$, then $g_{\mathbb{F}}(R) \le 2 \dim_{\mathbb{F}} V$. -/
theorem maxPairingRank_le_two_mul_finrank_of_infinite [Infinite F] [FiniteDimensional F R]
    [FiniteDimensional F V] (hfaith : IsFaithfulAction F R V) :
    maxPairingRank F R ≤ 2 * Module.finrank F V := by
  obtain ⟨v, -, -, -, hJsq, hfin_quot⟩ := exists_cyclic_annIdeal hfaith
  let J : Ideal R := annIdeal R v
  let JF : Submodule F R := J.restrictScalars F
  obtain ⟨E, hcompl⟩ := Submodule.exists_isCompl JF
  have hE_fin : Module.finrank F E = Module.finrank F (R ⧸ JF) :=
    (JF.quotientEquivOfIsCompl E hcompl).symm.finrank_eq
  have hquot_eq : Module.finrank F (R ⧸ JF) = Module.finrank F (R ⧸ J) := rfl
  have hr_le : Module.finrank F (R ⧸ J) ≤ Module.finrank F V := by
    rw [hfin_quot]
    exact Submodule.finrank_le (LinearMap.range (evalAt F R v))
  have hAnn_fin : Module.finrank F JF.dualAnnihilator = Module.finrank F (R ⧸ JF) := by
    have hdu := (Submodule.dualQuotEquivDualAnnihilator JF).symm.finrank_eq
    rw [hdu]
    exact Subspace.dual_finrank_eq
  obtain ⟨lam, hlam⟩ := exists_pairing_finrank_eq_maxPairingRank (F := F) (R := R)
  rw [← hlam]
  let s : R →ₗ[F] Module.Dual F R := mulPairing F R lam
  have hrange_eq : LinearMap.range s = Submodule.map s E ⊔ Submodule.map s JF := by
    rw [← Submodule.map_top s, ← hcompl.sup_eq_top, sup_comm, Submodule.map_sup]
  have hJmap_le : Submodule.map s JF ≤ JF.dualAnnihilator := by
    rintro _ ⟨j₁, hj₁, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro j₂ hj₂
    have hjmul : j₁ * j₂ ∈ J * J := Ideal.mul_mem_mul hj₁ hj₂
    rw [hJsq, Submodule.mem_bot] at hjmul
    simp [s, hjmul]
  have hsup_le : Module.finrank F ↥(Submodule.map s E ⊔ Submodule.map s JF) ≤
      Module.finrank F ↥(Submodule.map s E) + Module.finrank F ↥(Submodule.map s JF) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map s E) (Submodule.map s JF)
    omega
  have hE_le : Module.finrank F ↥(Submodule.map s E) ≤ Module.finrank F E :=
    Submodule.finrank_map_le s E
  have hJ_le : Module.finrank F ↥(Submodule.map s JF) ≤ Module.finrank F JF.dualAnnihilator :=
    Submodule.finrank_mono hJmap_le
  rw [hrange_eq]
  omega

end Cyclic

/-! ### Tensor Products of Faithful Actions and Pairing Spaces (`lem:faithfultensor`) -/

section TensorFaithful

private def tensorRightRingHom (F T V W : Type*) [Field F] [CommRing T] [Algebra F T]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W] :
    T →+* Module.End F (V ⊗[F] W) where
  toFun t := LinearMap.lTensor V (Algebra.lsmul F F W t)
  map_one' := by ext v w; simp
  map_mul' t₁ t₂ := by ext v w; simp
  map_zero' := by ext v w; simp
  map_add' t₁ t₂ := by ext v w; simp

/-- The right-factor $T$-module structure on $V \otimes_F W$ induced by $T \curvearrowright W$. -/
@[instance_reducible]
def tensorRightModule (F T V W : Type*) [Field F] [CommRing T] [Algebra F T]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W] :
    Module T (V ⊗[F] W) :=
  Module.compHom (V ⊗[F] W) (tensorRightRingHom F T V W)

private theorem tensorRightModule_tmul {F T V W : Type*} [Field F] [CommRing T] [Algebra F T]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W]
    (t : T) (v : V) (w : W) :
    let _ := tensorRightModule F T V W
    t • (v ⊗ₜ[F] w) = v ⊗ₜ[F] (t • w) :=
  rfl

private theorem tensorRightIsScalarTower (F T V W : Type*) [Field F] [CommRing T] [Algebra F T]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W] :
    let _ := tensorRightModule F T V W
    IsScalarTower F T (V ⊗[F] W) := by
  let _ := tensorRightModule F T V W
  refine ⟨fun c t x ↦ ?_⟩
  induction x with
  | tmul v w =>
      rw [tensorRightModule_tmul, tensorRightModule_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul, smul_assoc]
  | add x y hx hy => simp [smul_add, hx, hy]

private theorem tensorSMulCommClass (F R T V W : Type*) [Field F] [CommRing R] [Algebra F R]
    [CommRing T] [Algebra F T] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W] :
    let _ := tensorRightModule F T V W
    SMulCommClass R T (V ⊗[F] W) := by
  let _ := tensorRightModule F T V W
  refine ⟨fun r t x ↦ ?_⟩
  induction x with
  | tmul v w =>
      rw [tensorRightModule_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        tensorRightModule_tmul]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- The $(R \otimes_F T)$-module structure on $V \otimes_F W$ obtained from
`TensorProduct.Algebra.module`. -/
@[instance_reducible]
def tensorProductModule (F R T V W : Type*) [Field F] [CommRing R] [Algebra F R]
    [CommRing T] [Algebra F T] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W] :
    Module (R ⊗[F] T) (V ⊗[F] W) :=
  let _ : Module T (V ⊗[F] W) := tensorRightModule F T V W
  let _ : IsScalarTower F T (V ⊗[F] W) := tensorRightIsScalarTower F T V W
  let _ : SMulCommClass R T (V ⊗[F] W) := tensorSMulCommClass F R T V W
  TensorProduct.Algebra.module

theorem tensorProductModule_tmul {F R T V W : Type*} [Field F] [CommRing R] [Algebra F R]
    [CommRing T] [Algebra F T] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W]
    (r : R) (t : T) (v : V) (w : W) :
    let _ := tensorProductModule F R T V W
    (r ⊗ₜ[F] t) • (v ⊗ₜ[F] w) = (r • v) ⊗ₜ[F] (t • w) := by
  dsimp [tensorProductModule, TensorProduct.Algebra.module, TensorProduct.Algebra.moduleAux,
    tensorRightModule, tensorRightRingHom]
  rfl

/-- Scalar tower compatibility for `tensorProductModule`. -/
theorem tensorProductIsScalarTower (F R T V W : Type*) [Field F] [CommRing R] [Algebra F R]
    [CommRing T] [Algebra F T] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W] :
    let _ := tensorProductModule F R T V W
    IsScalarTower F (R ⊗[F] T) (V ⊗[F] W) := by
  let _ := tensorProductModule F R T V W
  refine ⟨fun c a z ↦ ?_⟩
  induction a with
  | add x y hx hy => simp [add_smul, hx, hy]
  | tmul r t =>
      induction z with
      | add u v hu hv => simp [smul_add, hu, hv]
      | tmul v w =>
          rw [TensorProduct.smul_tmul', tensorProductModule_tmul, tensorProductModule_tmul,
            smul_assoc, TensorProduct.smul_tmul']

private theorem tensorProduct_map_injective {F A B C D : Type*} [Field F]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]
    {f : A →ₗ[F] C} {g : B →ₗ[F] D}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  have : Module.Flat F A := Module.Flat.of_free
  have : Module.Flat F D := Module.Flat.of_free
  have hf' : Function.Injective (f.rTensor D) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hf
  have hg' : Function.Injective (g.lTensor A) :=
    Module.Flat.lTensor_preserves_injective_linearMap g hg
  have hcomp : TensorProduct.map f g = (f.rTensor D).comp (g.lTensor A) := by
    ext a b; simp
  rw [hcomp]
  exact hf'.comp hg'

private theorem homTensorHomMap_injective {F A B C D : Type*} [Field F]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D] :
    Function.Injective (TensorProduct.homTensorHomMap (.id F) A B C D) := by
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have hz : TensorProduct.homTensorHomMap (.id F) A B C D z = 0 := by simp [z, hxy]
  let bBD := Module.Free.chooseBasis F (B →ₗ[F] D)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  let t := s.biUnion fun p ↦ (bBD.repr p.2).support
  let c : _ → (A →ₗ[F] C) := fun j ↦ ∑ p ∈ s, (bBD.repr p.2 j) • p.1
  have hz_sum : z = ∑ j ∈ t, c j ⊗ₜ[F] bBD j := by
    rw [hs]
    calc
      ∑ p ∈ s, p.1 ⊗ₜ[F] p.2
          = ∑ p ∈ s, p.1 ⊗ₜ[F] ∑ j ∈ t, (bBD.repr p.2 j) • bBD j := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              congr 1
              symm
              have hlin := bBD.linearCombination_repr p.2
              rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
              rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem
                (fun q : (A →ₗ[F] C) × (B →ₗ[F] D) ↦ (bBD.repr q.2).support) hp)]
              · exact hlin
              · intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
      _ = ∑ j ∈ t, (∑ p ∈ s, (bBD.repr p.2 j) • p.1) ⊗ₜ[F] bBD j := by
              simp_rw [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.sum_tmul,
                TensorProduct.smul_tmul']
              exact Finset.sum_comm
  have hc : ∀ j ∈ t, c j = 0 := by
    intro j hj
    ext a
    have hdual : ∀ φ : Module.Dual F C, φ (c j a) = 0 := by
      intro φ
      have hmap : (TensorProduct.lid F D).toLinearMap ∘ₗ (LinearMap.rTensor D φ) ∘ₗ
          (TensorProduct.homTensorHomMap (.id F) A B C D z) = 0 := by
        rw [hz]; simp
      have hcomb : ∀ b : B, ∑ k ∈ t, φ (c k a) • bBD k b = 0 := by
        intro b
        have heval := congr_arg (fun f : A ⊗[F] B →ₗ[F] D ↦ f (a ⊗ₜ b)) hmap
        rw [hz_sum, map_sum] at heval
        simpa [TensorProduct.homTensorHomMap_apply, map_sum, Finset.sum_apply,
          LinearMap.smul_apply] using heval
      have hlin : ∑ k ∈ t, φ (c k a) • bBD k = 0 := by
        ext b
        simpa [Finset.sum_apply, LinearMap.smul_apply] using hcomb b
      exact linearIndependent_iff'.mp bBD.linearIndependent t (fun k ↦ φ (c k a)) hlin j hj
    exact (Module.forall_dual_apply_eq_zero_iff F (c j a)).mp hdual
  rw [hz_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by simp [hc j hj]

/-- **Faithfulness under tensor products (`lem:faithfultensor`, part 1)**: if $R$ acts
faithfully on $V$ and $T$ acts faithfully on $W$, then $R \otimes_F T$ acts faithfully on
$V \otimes_F W$ via `TensorProduct.Algebra.module`. -/
theorem isFaithfulAction_tensorProduct {F R V T W : Type*} [Field F]
    [CommRing R] [Algebra F R] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [CommRing T] [Algebra F T] [AddCommGroup W] [Module F W] [Module T W] [IsScalarTower F T W]
    (hRV : IsFaithfulAction F R V) (hTW : IsFaithfulAction F T W) :
    let _ := tensorProductModule F R T V W
    let _ := tensorProductIsScalarTower F R T V W
    IsFaithfulAction F (R ⊗[F] T) (V ⊗[F] W) := by
  let _ := tensorProductModule F R T V W
  let _ := tensorProductIsScalarTower F R T V W
  rw [isFaithfulAction_iff]
  intro x hx
  have hinjV : Function.Injective (Algebra.lsmul F F V : R →ₐ[F] Module.End F V).toLinearMap :=
    (isFaithfulAction_def F R V).mp hRV
  have hinjW : Function.Injective (Algebra.lsmul F F W : T →ₐ[F] Module.End F W).toLinearMap :=
    (isFaithfulAction_def F T W).mp hTW
  let Φ : R ⊗[F] T →ₗ[F] (V ⊗[F] W →ₗ[F] V ⊗[F] W) :=
    (TensorProduct.homTensorHomMap (.id F) V W V W).comp
      (TensorProduct.map
        (Algebra.lsmul F F V : R →ₐ[F] Module.End F V).toLinearMap
        (Algebra.lsmul F F W : T →ₐ[F] Module.End F W).toLinearMap)
  have hΦ : ∀ (a : R ⊗[F] T) (z : V ⊗[F] W), Φ a z = a • z := by
    intro a z
    induction a with
    | add x₁ x₂ hx₁ hx₂ => simp [add_smul, hx₁, hx₂]
    | tmul r t =>
        induction z with
        | add z₁ z₂ hz₁ hz₂ => simp [smul_add, hz₁, hz₂]
        | tmul v w =>
            simp [Φ, TensorProduct.homTensorHomMap_apply, tensorProductModule_tmul]
  have hΦx : Φ x = 0 := by
    apply LinearMap.ext
    intro z
    rw [hΦ x z, hx z, LinearMap.zero_apply]
  have hinjΦ : Function.Injective Φ :=
    homTensorHomMap_injective.comp (tensorProduct_map_injective hinjV hinjW)
  exact hinjΦ (hΦx.trans (map_zero Φ).symm)

/-- **Tensor product of pairing spaces (`lem:faithfultensor`, part 2)**: under the canonical
equivalence $(R^* \otimes_F T^*) \simeq_F (R \otimes_F T)^*$, the tensor product matrix
space $S_R \otimes S_T$ maps isomorphically onto $S_{R \otimes_F T}$. -/
theorem pairingSpace_tensorProduct_map (F R T : Type*) [Field F] [CommRing R] [Algebra F R]
    [CommRing T] [Algebra F T] [FiniteDimensional F R] [FiniteDimensional F T] :
    ((tensorMatSpace (pairingSpace F R) (pairingSpace F T)).map
      (((LinearEquiv.refl F (R ⊗[F] T)).arrowCongr
        (TensorProduct.dualDistribEquiv F R T) :
        _ ≃ₗ[F] (R ⊗[F] T →ₗ[F] Module.Dual F (R ⊗[F] T)))).toLinearMap) =
      pairingSpace F (R ⊗[F] T) := by
  let eDual := TensorProduct.dualDistribEquiv F R T
  let e : (R ⊗[F] T →ₗ[F] Module.Dual F R ⊗[F] Module.Dual F T) ≃ₗ[F]
      (R ⊗[F] T →ₗ[F] Module.Dual F (R ⊗[F] T)) :=
    (LinearEquiv.refl F (R ⊗[F] T)).arrowCongr eDual
  have hpure : ∀ (lam : Module.Dual F R) (mu : Module.Dual F T),
      e (TensorProduct.map (mulPairing F R lam) (mulPairing F T mu)) =
        mulPairing F (R ⊗[F] T) (eDual (lam ⊗ₜ[F] mu)) := by
    intro lam mu
    apply TensorProduct.ext'; intro r₁ t₁
    apply TensorProduct.ext'; intro r₂ t₂
    simp only [e, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
      TensorProduct.map_tmul, mulPairing_apply, eDual, TensorProduct.dualDistribEquiv_tmul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine tensorMatSpace_induction (S := pairingSpace F R) (T := pairingSpace F T)
      (P := fun f ↦ e f ∈ pairingSpace F (R ⊗[F] T))
      (by simp)
      (fun f g hf hg ↦ by simpa [map_add] using Submodule.add_mem _ hf hg)
      (fun c f hf ↦ by simpa [map_smul] using Submodule.smul_mem _ c hf) ?_ hf
    rintro s hs t ht
    obtain ⟨lam, rfl⟩ := (mem_pairingSpace_iff s).mp hs
    obtain ⟨mu, rfl⟩ := (mem_pairingSpace_iff t).mp ht
    rw [hpure lam mu]
    exact mulPairing_mem_pairingSpace _
  · rintro s hs
    obtain ⟨nu, rfl⟩ := (mem_pairingSpace_iff s).mp hs
    obtain ⟨z, rfl⟩ := eDual.surjective nu
    clear hs
    refine ⟨e.symm (mulPairing F (R ⊗[F] T) (eDual z)), ?_, e.apply_symm_apply _⟩
    induction z with
    | add x y hx hy =>
        have hadd : mulPairing F (R ⊗[F] T) (eDual (x + y)) =
            mulPairing F (R ⊗[F] T) (eDual x) + mulPairing F (R ⊗[F] T) (eDual y) := by
          rw [map_add, mulPairing_add]
        rw [hadd, map_add]
        exact Submodule.add_mem _ hx hy
    | tmul lam mu =>
        rw [← hpure lam mu, e.symm_apply_apply]
        exact map_mem_tensorMatSpace (mulPairing_mem_pairingSpace lam)
          (mulPairing_mem_pairingSpace mu)

/-- The rank of a tensor product of two linear maps is the product of their ranks. -/
theorem finrank_range_tensorProduct_map {F U U' W W' : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup U'] [Module F U']
    [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
    (s : U →ₗ[F] W) (t : U' →ₗ[F] W') :
    Module.finrank F (LinearMap.range (TensorProduct.map s t)) =
      Module.finrank F (LinearMap.range s) * Module.finrank F (LinearMap.range t) := by
  let i : (LinearMap.range s) ⊗[F] (LinearMap.range t) →ₗ[F] W ⊗[F] W' :=
    TensorProduct.map (LinearMap.range s).subtype (LinearMap.range t).subtype
  let q : U ⊗[F] U' →ₗ[F] (LinearMap.range s) ⊗[F] (LinearMap.range t) :=
    TensorProduct.map s.rangeRestrict t.rangeRestrict
  have hfac : TensorProduct.map s t = i.comp q := by ext u u'; rfl
  have hi : Function.Injective i :=
    tensorProduct_map_injective (Submodule.subtype_injective _) (Submodule.subtype_injective _)
  have hq : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, ← top_le_iff,
      ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨⟨w, u, rfl⟩, ⟨w', u', rfl⟩, rfl⟩
    exact ⟨u ⊗ₜ u', rfl⟩
  have hrange : LinearMap.range (TensorProduct.map s t) = LinearMap.range i := by
    rw [hfac, LinearMap.range_comp, LinearMap.range_eq_top.mpr hq, Submodule.map_top]
  have hfree1 : Module.Free F (LinearMap.range s) := Module.Free.of_divisionRing F _
  have hfree2 : Module.Free F (LinearMap.range t) := Module.Free.of_divisionRing F _
  rw [hrange, LinearMap.finrank_range_of_inj hi, Module.finrank_tensorProduct]

/-- Supermultiplicativity of `maxRank` under `tensorMatSpace`. -/
theorem mul_le_maxRank_tensorMatSpace {F U U' W W' : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup U'] [Module F U']
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup W'] [Module F W'] [FiniteDimensional F W']
    (S : Submodule F (U →ₗ[F] W)) (T : Submodule F (U' →ₗ[F] W')) :
    maxRank S * maxRank T ≤ maxRank (tensorMatSpace S T) := by
  obtain ⟨s, hs, hfinS⟩ := exists_mem_finrank_eq_maxRank S
  obtain ⟨t, ht, hfinT⟩ := exists_mem_finrank_eq_maxRank T
  rw [← hfinS, ← hfinT, ← finrank_range_tensorProduct_map s t]
  exact le_maxRank (map_mem_tensorMatSpace hs ht)

/-- **Supermultiplicativity of maximum pairing rank (`lem:faithfultensor`, part 3)**:
$g_{\mathbb{F}}(R) g_{\mathbb{F}}(T) \le g_{\mathbb{F}}(R \otimes_{\mathbb{F}} T)$. -/
theorem mul_le_maxPairingRank_tensorProduct (F R T : Type*) [Field F]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [CommRing T] [Algebra F T] [FiniteDimensional F T] :
    maxPairingRank F R * maxPairingRank F T ≤ maxPairingRank F (R ⊗[F] T) := by
  have hcongr := maxRank_congr (LinearEquiv.refl F (R ⊗[F] T))
    (TensorProduct.dualDistribEquiv F R T) (tensorMatSpace (pairingSpace F R) (pairingSpace F T))
  rw [pairingSpace_tensorProduct_map F R T] at hcongr
  rw [maxPairingRank_def, maxPairingRank_def, maxPairingRank_def, hcongr]
  exact mul_le_maxRank_tensorMatSpace (pairingSpace F R) (pairingSpace F T)

private def tensorPowSuccAddEquiv (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    (p : ℕ) : (q : ℕ) →
      tensorPowSucc F R p ⊗[F] tensorPowSucc F R q ≃ₐ[F] tensorPowSucc F R (p + q + 1)
  | 0 =>
      (Algebra.TensorProduct.congr AlgEquiv.refl (tensorPowSuccZeroEquiv F R)).trans
        (tensorPowSuccStepEquiv F R p).symm
  | q + 1 =>
      (Algebra.TensorProduct.congr AlgEquiv.refl (tensorPowSuccStepEquiv F R q)).trans
        (((Algebra.TensorProduct.assoc (R := F) (S := F) (A := tensorPowSucc F R p)
            F (tensorPowSucc F R q) R).symm).trans
          ((Algebra.TensorProduct.congr (tensorPowSuccAddEquiv F R p q) AlgEquiv.refl).trans
            (tensorPowSuccStepEquiv F R (p + q + 1)).symm))

/-- Supermultiplicativity of `maxPairingRank` on tensor powers `tensorPowSucc`. -/
theorem maxPairingRank_tensorPowSucc_supermul (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] (p q : ℕ) :
    maxPairingRank F (tensorPowSucc F R p) * maxPairingRank F (tensorPowSucc F R q) ≤
      maxPairingRank F (tensorPowSucc F R (p + q + 1)) := by
  rw [← maxPairingRank_congr (tensorPowSuccAddEquiv F R p q).symm]
  exact mul_le_maxPairingRank_tensorProduct F (tensorPowSucc F R p) (tensorPowSucc F R q)

private def modTensorPowAddEquiv (F U : Type*) [Field F] [AddCommGroup U] [Module F U]
    (p : ℕ) : (q : ℕ) →
      modTensorPow F U p ⊗[F] modTensorPow F U q ≃ₗ[F] modTensorPow F U (p + q + 1)
  | 0 =>
      (TensorProduct.congr (LinearEquiv.refl F _) (modTensorPowZeroEquiv F U)).trans
        (modTensorPowStepEquiv F U p).symm
  | q + 1 =>
      (TensorProduct.congr (LinearEquiv.refl F _) (modTensorPowStepEquiv F U q)).trans
        ((TensorProduct.assoc F (modTensorPow F U p) (modTensorPow F U q) U).symm.trans
          ((TensorProduct.congr (modTensorPowAddEquiv F U p q) (LinearEquiv.refl F U)).trans
            (modTensorPowStepEquiv F U (p + q + 1)).symm))

private theorem submodule_map_arrowCongr_trans {F U₁ U₂ U₃ W₁ W₂ W₃ : Type*} [Field F]
    [AddCommMonoid U₁] [Module F U₁] [AddCommMonoid U₂] [Module F U₂]
    [AddCommMonoid U₃] [Module F U₃] [AddCommMonoid W₁] [Module F W₁]
    [AddCommMonoid W₂] [Module F W₂] [AddCommMonoid W₃] [Module F W₃]
    (eU₁ : U₁ ≃ₗ[F] U₂) (eU₂ : U₂ ≃ₗ[F] U₃)
    (eW₁ : W₁ ≃ₗ[F] W₂) (eW₂ : W₂ ≃ₗ[F] W₃)
    (S : Submodule F (U₁ →ₗ[F] W₁)) :
    S.map ((eU₁.trans eU₂).arrowCongr (eW₁.trans eW₂) :
        (U₁ →ₗ[F] W₁) ≃ₗ[F] (U₃ →ₗ[F] W₃)).toLinearMap =
      (S.map (eU₁.arrowCongr eW₁).toLinearMap).map (eU₂.arrowCongr eW₂).toLinearMap := by
  have hcomp : ((eU₁.trans eU₂).arrowCongr (eW₁.trans eW₂) :
        (U₁ →ₗ[F] W₁) ≃ₗ[F] (U₃ →ₗ[F] W₃)).toLinearMap =
      (eU₂.arrowCongr eW₂).toLinearMap.comp (eU₁.arrowCongr eW₁).toLinearMap :=
    DFunLike.ext _ _ fun f ↦ DFunLike.ext _ _ fun u₃ ↦ rfl
  rw [hcomp, Submodule.map_comp]

private theorem submodule_map_arrowCongr_symm_cancel {F U₁ U₂ W₁ W₂ : Type*} [Field F]
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (eU : U₁ ≃ₗ[F] U₂) (eW : W₁ ≃ₗ[F] W₂) (S : Submodule F (U₂ →ₗ[F] W₂)) :
    (S.map (eU.symm.arrowCongr eW.symm).toLinearMap).map (eU.arrowCongr eW).toLinearMap = S := by
  ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe]; constructor
  · rintro ⟨g, ⟨s, hs, rfl⟩, rfl⟩; convert hs using 1; ext x; simp
  · intro hf; refine ⟨(eU.symm.arrowCongr eW.symm) f, ⟨f, hf, rfl⟩, ?_⟩; ext x; simp

private theorem submodule_map_arrowCongr_refl {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (S : Submodule F (U →ₗ[F] W)) :
    S.map ((LinearEquiv.refl F U).arrowCongr (LinearEquiv.refl F W)).toLinearMap = S := by
  ext s; simp only [Submodule.mem_map_equiv]; convert Iff.rfl using 2; ext x; simp

private theorem tensorMatSpace_congr_map {F U₁ U₂ U₁' U₂' W₁ W₂ W₁' W₂' : Type*}
    [Field F] [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup U₁'] [Module F U₁'] [AddCommGroup U₂'] [Module F U₂']
    [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    [AddCommGroup W₁'] [Module F W₁'] [AddCommGroup W₂'] [Module F W₂']
    (eU₁ : U₁ ≃ₗ[F] U₁') (eW₁ : W₁ ≃ₗ[F] W₁')
    (eU₂ : U₂ ≃ₗ[F] U₂') (eW₂ : W₂ ≃ₗ[F] W₂')
    (S₁ : Submodule F (U₁ →ₗ[F] W₁)) (S₂ : Submodule F (U₂ →ₗ[F] W₂)) :
    (tensorMatSpace S₁ S₂).map
      ((TensorProduct.congr eU₁ eU₂).arrowCongr (TensorProduct.congr eW₁ eW₂)).toLinearMap =
      tensorMatSpace (S₁.map (eU₁.arrowCongr eW₁).toLinearMap)
        (S₂.map (eU₂.arrowCongr eW₂).toLinearMap) := by
  let eU := TensorProduct.congr eU₁ eU₂
  let eW := TensorProduct.congr eW₁ eW₂
  have hmap : ∀ (s₁ : U₁ →ₗ[F] W₁) (s₂ : U₂ →ₗ[F] W₂),
      (eU.arrowCongr eW) (TensorProduct.map s₁ s₂) =
        TensorProduct.map ((eU₁.arrowCongr eW₁) s₁) ((eU₂.arrowCongr eW₂) s₂) := by
    intro s₁ s₂; ext u₁' u₂'; simp [eU, eW]
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine tensorMatSpace_induction (S := S₁) (T := S₂)
      (P := fun f ↦ (eU.arrowCongr eW) f ∈ _)
      (by simp)
      (fun f g hf hg ↦ by simpa [map_add] using Submodule.add_mem _ hf hg)
      (fun c f hf ↦ by simpa [map_smul] using Submodule.smul_mem _ c hf) ?_ hf
    rintro s₁ hs₁ s₂ hs₂; rw [hmap]
    exact map_mem_tensorMatSpace (Submodule.mem_map_of_mem hs₁) (Submodule.mem_map_of_mem hs₂)
  · intro f hf
    refine tensorMatSpace_induction
      (S := S₁.map (eU₁.arrowCongr eW₁).toLinearMap)
      (T := S₂.map (eU₂.arrowCongr eW₂).toLinearMap)
      (P := fun f ↦ f ∈ (tensorMatSpace S₁ S₂).map (eU.arrowCongr eW).toLinearMap)
      (Submodule.zero_mem _)
      (fun f g hf hg ↦ Submodule.add_mem _ hf hg)
      (fun c f hf ↦ Submodule.smul_mem _ c hf) ?_ hf
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    change TensorProduct.map ((eU₁.arrowCongr eW₁) s₁) ((eU₂.arrowCongr eW₂) s₂) ∈ _
    rw [← hmap s₁ s₂]
    exact ⟨TensorProduct.map s₁ s₂, map_mem_tensorMatSpace hs₁ hs₂, rfl⟩

private theorem tensorMatSpace_assoc_map {F U₁ U₂ U₃ W₁ W₂ W₃ : Type*} [Field F]
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup U₃] [Module F U₃] [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] [AddCommGroup W₃] [Module F W₃]
    (S₁ : Submodule F (U₁ →ₗ[F] W₁)) (S₂ : Submodule F (U₂ →ₗ[F] W₂))
    (S₃ : Submodule F (U₃ →ₗ[F] W₃)) :
    (tensorMatSpace S₁ (tensorMatSpace S₂ S₃)).map
      ((TensorProduct.assoc F U₁ U₂ U₃).symm.arrowCongr
        (TensorProduct.assoc F W₁ W₂ W₃).symm).toLinearMap =
      tensorMatSpace (tensorMatSpace S₁ S₂) S₃ := by
  let eU := (TensorProduct.assoc F U₁ U₂ U₃).symm
  let eW := (TensorProduct.assoc F W₁ W₂ W₃).symm
  have hmap : ∀ (s₁ : U₁ →ₗ[F] W₁) (s₂ : U₂ →ₗ[F] W₂)
      (s₃ : U₃ →ₗ[F] W₃),
      (eU.arrowCongr eW) (TensorProduct.map s₁ (TensorProduct.map s₂ s₃)) =
        TensorProduct.map (TensorProduct.map s₁ s₂) s₃ := by
    intro s₁ s₂ s₃
    apply TensorProduct.ext'
    intro u₁₂ u₃
    induction u₁₂ with
    | add x y hx hy => simp [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul u₁ u₂ => simp [eU, eW]
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine tensorMatSpace_induction (S := S₁) (T := tensorMatSpace S₂ S₃)
      (P := fun f ↦ (eU.arrowCongr eW) f ∈ tensorMatSpace (tensorMatSpace S₁ S₂) S₃)
      (by simp)
      (fun f g hf hg ↦ by simpa [map_add] using Submodule.add_mem _ hf hg)
      (fun c f hf ↦ by simpa [map_smul] using Submodule.smul_mem _ c hf) ?_ hf
    intro s₁ hs₁ f hf
    refine tensorMatSpace_induction (S := S₂) (T := S₃)
      (P := fun f ↦ (eU.arrowCongr eW) (TensorProduct.map s₁ f) ∈
        tensorMatSpace (tensorMatSpace S₁ S₂) S₃)
      (by simp)
      (fun x y hx hy ↦ by
        rw [TensorProduct.map_add_right, map_add]
        exact Submodule.add_mem _ hx hy)
      (fun c x hx ↦ by
        rw [TensorProduct.map_smul_right, map_smul]
        exact Submodule.smul_mem _ c hx)
      (fun s₂ hs₂ s₃ hs₃ ↦ by
        rw [hmap s₁ s₂ s₃]
        exact map_mem_tensorMatSpace (map_mem_tensorMatSpace hs₁ hs₂) hs₃)
      hf
  · intro f hf
    refine tensorMatSpace_induction (S := tensorMatSpace S₁ S₂) (T := S₃)
      (P := fun f ↦ f ∈ (tensorMatSpace S₁ (tensorMatSpace S₂ S₃)).map
        (eU.arrowCongr eW).toLinearMap)
      (Submodule.zero_mem _)
      (fun f g hf hg ↦ Submodule.add_mem _ hf hg)
      (fun c f hf ↦ Submodule.smul_mem _ c hf) ?_ hf
    intro f hf s₃ hs₃
    refine tensorMatSpace_induction (S := S₁) (T := S₂)
      (P := fun f ↦ TensorProduct.map f s₃ ∈
        (tensorMatSpace S₁ (tensorMatSpace S₂ S₃)).map (eU.arrowCongr eW).toLinearMap)
      (by simp)
      (fun x y hx hy ↦ by
        rw [TensorProduct.map_add_left]
        exact Submodule.add_mem _ hx hy)
      (fun c x hx ↦ by
        rw [TensorProduct.map_smul_left]
        exact Submodule.smul_mem _ c hx)
      (fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [← hmap s₁ s₂ s₃]
        exact ⟨TensorProduct.map s₁ (TensorProduct.map s₂ s₃),
          map_mem_tensorMatSpace hs₁ (map_mem_tensorMatSpace hs₂ hs₃), rfl⟩)
      hf

private theorem matSpaceTensorPow_add_map {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (S : Submodule F (U →ₗ[F] W)) (p : ℕ) : (q : ℕ) →
      (tensorMatSpace (matSpaceTensorPow S p) (matSpaceTensorPow S q)).map
        ((modTensorPowAddEquiv F U p q).arrowCongr
          (modTensorPowAddEquiv F W p q)).toLinearMap =
        matSpaceTensorPow S (p + q + 1)
  | 0 => by
      have h0 : (tensorMatSpace (matSpaceTensorPow S p) (matSpaceTensorPow S 0)).map
          ((TensorProduct.congr (LinearEquiv.refl F _) (modTensorPowZeroEquiv F U)).arrowCongr
            (TensorProduct.congr (LinearEquiv.refl F _)
              (modTensorPowZeroEquiv F W))).toLinearMap =
          tensorMatSpace (matSpaceTensorPow S p) S := by
        rw [tensorMatSpace_congr_map, submodule_map_arrowCongr_refl, matSpaceTensorPow_zero_map]
      have h1 : (tensorMatSpace (matSpaceTensorPow S p) S).map
          ((modTensorPowStepEquiv F U p).symm.arrowCongr
            (modTensorPowStepEquiv F W p).symm).toLinearMap =
          matSpaceTensorPow S (p + 1) := by
        rw [← matSpaceTensorPow_succ_map S p]
        exact submodule_map_arrowCongr_symm_cancel
          (modTensorPowStepEquiv F U p).symm (modTensorPowStepEquiv F W p).symm
          (matSpaceTensorPow S (p + 1))
      dsimp only [modTensorPowAddEquiv]
      rw [submodule_map_arrowCongr_trans, h0, h1]
  | q + 1 => by
      have ih := matSpaceTensorPow_add_map S p q
      have hstep := matSpaceTensorPow_succ_map S q
      have hstep2 : (tensorMatSpace (matSpaceTensorPow S (p + q + 1)) S).map
          ((modTensorPowStepEquiv F U (p + q + 1)).symm.arrowCongr
            (modTensorPowStepEquiv F W (p + q + 1)).symm).toLinearMap =
          matSpaceTensorPow S (p + (q + 1) + 1) := by
        rw [← matSpaceTensorPow_succ_map S (p + q + 1)]
        exact submodule_map_arrowCongr_symm_cancel
          (modTensorPowStepEquiv F U (p + q + 1)).symm
          (modTensorPowStepEquiv F W (p + q + 1)).symm
          (matSpaceTensorPow S (p + (q + 1) + 1))
      dsimp only [modTensorPowAddEquiv]
      rw [submodule_map_arrowCongr_trans, submodule_map_arrowCongr_trans,
        submodule_map_arrowCongr_trans, tensorMatSpace_congr_map, submodule_map_arrowCongr_refl,
        hstep, tensorMatSpace_assoc_map, tensorMatSpace_congr_map, ih,
        submodule_map_arrowCongr_refl, hstep2]

/-- Supermultiplicativity of `maxRank` on matrix-space tensor powers `matSpaceTensorPow`. -/
theorem maxRank_matSpaceTensorPow_supermul {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (S : Submodule F (U →ₗ[F] W)) (p q : ℕ) :
    maxRank (matSpaceTensorPow S p) * maxRank (matSpaceTensorPow S q) ≤
      maxRank (matSpaceTensorPow S (p + q + 1)) := by
  rw [← matSpaceTensorPow_add_map S p q,
    maxRank_congr (modTensorPowAddEquiv F U p q) (modTensorPowAddEquiv F W p q)]
  exact mul_le_maxRank_tensorMatSpace (matSpaceTensorPow S p) (matSpaceTensorPow S q)

end TensorFaithful

/-! ### Arbitrary Fields and Regularized Rank Convergence (`prop:faithfulregg`) -/

section RegRank

private def modTensorPowModuleBundle (F R V : Type*) [Field F] [CommRing R] [Algebra F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V] :
    (q : ℕ) → Σ' (m : Module (tensorPowSucc F R q) (modTensorPow F V q)),
      @IsScalarTower F (tensorPowSucc F R q) (modTensorPow F V q) _ m.toSMul _
  | 0 => ⟨inferInstanceAs (Module R V), inferInstanceAs (IsScalarTower F R V)⟩
  | q + 1 =>
      let prev := modTensorPowModuleBundle F R V q
      let _ := prev.1
      let _ := prev.2
      ⟨tensorProductModule F (tensorPowSucc F R q) R (modTensorPow F V q) V,
        tensorProductIsScalarTower F (tensorPowSucc F R q) R (modTensorPow F V q) V⟩

private theorem isFaithfulAction_tensorPowSucc {F R V : Type*} [Field F] [CommRing R] [Algebra F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    (hfaith : IsFaithfulAction F R V) (q : ℕ) :
    let _ := (modTensorPowModuleBundle F R V q).1
    let _ := (modTensorPowModuleBundle F R V q).2
    IsFaithfulAction F (tensorPowSucc F R q) (modTensorPow F V q) := by
  induction q with
  | zero => exact hfaith
  | succ q ih =>
      let _ := (modTensorPowModuleBundle F R V q).1
      let _ := (modTensorPowModuleBundle F R V q).2
      exact isFaithfulAction_tensorProduct (R := tensorPowSucc F R q) (V := modTensorPow F V q)
        (T := R) (W := V) ih hfaith

private theorem pow_le_maxPairingRank_tensorPowSucc {F R : Type*} [Field F] [CommRing R]
    [Algebra F R] [FiniteDimensional F R] (q : ℕ) :
    (maxPairingRank F R) ^ (q + 1) ≤ maxPairingRank F (tensorPowSucc F R q) := by
  induction q with
  | zero => rw [pow_one, maxPairingRank_tensorPowSucc_zero]
  | succ q ih =>
      calc
        (maxPairingRank F R) ^ (q + 1 + 1)
            = (maxPairingRank F R) ^ (q + 1) * maxPairingRank F R := pow_succ _ (q + 1)
        _ ≤ maxPairingRank F (tensorPowSucc F R q) * maxPairingRank F (tensorPowSucc F R 0) := by
            rw [maxPairingRank_tensorPowSucc_zero]
            exact Nat.mul_le_mul_right _ ih
        _ ≤ maxPairingRank F (tensorPowSucc F R (q + 0 + 1)) :=
            maxPairingRank_tensorPowSucc_supermul F R q 0

private theorem subsingleton_of_faithful_finrank_zero {F R V : Type*} [Field F] [CommRing R]
    [Algebra F R] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [FiniteDimensional F V] (hfaith : IsFaithfulAction F R V) (hV : Module.finrank F V = 0) :
    Subsingleton R := by
  have hsubV : Subsingleton V := (Module.finrank_zero_iff (R := F) (M := V)).mp hV
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  rw [← sub_eq_zero]
  exact (isFaithfulAction_iff.mp hfaith) (r₁ - r₂) fun v ↦ Subsingleton.elim _ _

private theorem maxPairingRank_le_finrank_of_infinite {F R V : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [FiniteDimensional F V] (hfaith : IsFaithfulAction F R V) :
    maxPairingRank F R ≤ Module.finrank F V := by
  by_cases hV0 : Module.finrank F V = 0
  · have : Subsingleton R := subsingleton_of_faithful_finrank_zero hfaith hV0
    have hR0 : Module.finrank F R = 0 := Module.finrank_zero_of_subsingleton
    have hle := maxPairingRank_le_finrank (F := F) (R := R)
    omega
  have hn_pos : (0 : ℝ) < Module.finrank F V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  have hpow : ∀ q : ℕ,
      (maxPairingRank F R) ^ (q + 1) ≤ 2 * (Module.finrank F V) ^ (q + 1) := by
    intro q
    let _ := (modTensorPowModuleBundle F R V q).1
    let _ := (modTensorPowModuleBundle F R V q).2
    have h2 := maxPairingRank_le_two_mul_finrank_of_infinite
      (isFaithfulAction_tensorPowSucc hfaith q)
    rw [finrank_modTensorPow] at h2
    exact le_trans (pow_le_maxPairingRank_tensorPowSucc (F := F) (R := R) q) h2
  by_contra! hlt
  set n : ℕ := Module.finrank F V
  set g : ℕ := maxPairingRank F R
  have hgn : n + 1 ≤ g := hlt
  have h1 : (1 : ℝ) + 1 / (n : ℝ) ≤ (g : ℝ) / (n : ℝ) := by
    have hgnR : (n : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast hgn
    nth_rw 1 [← div_self hn_pos.ne']
    rw [← add_div]
    exact div_le_div_of_nonneg_right hgnR hn_pos.le
  have hpowR : ((g : ℝ) / (n : ℝ)) ^ (2 * n + 1) ≤ 2 := by
    have hnat : (g : ℝ) ^ (2 * n + 1) ≤ 2 * (n : ℝ) ^ (2 * n + 1) := by
      exact_mod_cast hpow (2 * n)
    rw [div_pow, div_le_iff₀ (pow_pos hn_pos (2 * n + 1))]
    linarith
  have hnonneg : (0 : ℝ) ≤ 1 + 1 / (n : ℝ) := add_nonneg zero_le_one (by positivity)
  have hbern : 1 + ((2 * n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) ≤
      (1 + 1 / (n : ℝ)) ^ (2 * n + 1) :=
    one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hn_pos.le]) (2 * n + 1)
  have hpow_mono : (1 + 1 / (n : ℝ)) ^ (2 * n + 1) ≤ ((g : ℝ) / (n : ℝ)) ^ (2 * n + 1) :=
    pow_le_pow_left₀ hnonneg h1 (2 * n + 1)
  have hbig : (2 : ℝ) < 1 + ((2 * n + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
    push_cast
    rw [add_mul, mul_assoc, mul_one_div_cancel hn_pos.ne', mul_one, one_mul]
    linarith [div_pos one_pos hn_pos]
  linarith

private theorem infinite_ratFunc (F : Type*) [Field F] : Infinite (RatFunc F) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ n)) fun m n h ↦ ?_
  have hpoly : (Polynomial.X : Polynomial F) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial F) (RatFunc F) h
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simpa [Polynomial.natDegree_X_pow] using hdeg

/-- **Rank bound for arbitrary fields (`prop:faithfulregg`, first inequality)**:
for every field $\mathbb{F}$, if $R$ acts faithfully on a finite-dimensional space $V$,
then $g_{\mathbb{F}}(R) \le \dim_{\mathbb{F}} V$. -/
theorem maxPairingRank_le_finrank_of_faithful {F R V : Type*} [Field F]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [FiniteDimensional F V] (hfaith : IsFaithfulAction F R V) :
    maxPairingRank F R ≤ Module.finrank F V := by
  let K := RatFunc F
  have : Infinite K := infinite_ratFunc F
  have hKK : IsFaithfulAction F K K := by
    rw [isFaithfulAction_iff]
    intro k hk; simpa using hk 1
  let _ : Module (K ⊗[F] R) (K ⊗[F] V) := tensorProductModule F K R K V
  let _ : IsScalarTower F (K ⊗[F] R) (K ⊗[F] V) := tensorProductIsScalarTower F K R K V
  have htowerK : IsScalarTower K (K ⊗[F] R) (K ⊗[F] V) := by
    have hact : ∀ (c : K) (a : K ⊗[F] R) (z : K ⊗[F] V),
        ((c ⊗ₜ[F] (1 : R)) * a) • z = c • (a • z) := by
      intro c a z
      induction a with
      | add x y hx hy => rw [mul_add, add_smul, add_smul, smul_add, hx, hy]
      | tmul k r =>
          induction z with
          | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]
          | tmul k' v =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorProductModule_tmul,
                tensorProductModule_tmul, smul_eq_mul, smul_eq_mul, mul_assoc,
                TensorProduct.smul_tmul', smul_eq_mul]
    refine ⟨fun c a z ↦ ?_⟩
    rw [Algebra.smul_def]
    exact hact c a z
  have hKR_faithF : IsFaithfulAction F (K ⊗[F] R) (K ⊗[F] V) :=
    isFaithfulAction_tensorProduct hKK hfaith
  have hKR_faithK : IsFaithfulAction K (K ⊗[F] R) (K ⊗[F] V) := by
    rw [isFaithfulAction_iff]
    exact isFaithfulAction_iff.mp hKR_faithF
  let bR := Module.Free.chooseBasis F R
  let bV := Module.Free.chooseBasis F V
  have : FiniteDimensional K (K ⊗[F] R) := Module.Finite.of_basis (bR.baseChange K)
  have : FiniteDimensional K (K ⊗[F] V) := Module.Finite.of_basis (bV.baseChange K)
  have hfin_KV : Module.finrank K (K ⊗[F] V) = Module.finrank F V := by
    rw [Module.finrank_eq_card_basis (bV.baseChange K), Module.finrank_eq_card_basis bV]
  have hboundK : maxPairingRank K (K ⊗[F] R) ≤ Module.finrank K (K ⊗[F] V) :=
    maxPairingRank_le_finrank_of_infinite hKR_faithK
  have hbase : maxPairingRank F R ≤ maxPairingRank K (K ⊗[F] R) := by
    obtain ⟨lam, hlam⟩ := exists_pairing_finrank_eq_maxPairingRank (F := F) (R := R)
    rw [← hlam]
    let _ : Module.Free F ↥(LinearMap.range (mulPairing F R lam)) :=
      Module.Free.of_divisionRing F ↥(LinearMap.range (mulPairing F R lam))
    set r := Module.finrank F (LinearMap.range (mulPairing F R lam))
    let b := Module.finBasis F (LinearMap.range (mulPairing F R lam))
    have hpre : ∀ i : Fin r, ∃ x : R, mulPairing F R lam x = (b i : Module.Dual F R) :=
      fun i ↦ (b i).2
    choose x hx using hpre
    let v : Fin r → Module.Dual F R := fun i ↦ mulPairing F R lam (x i)
    have hv_li : LinearIndependent F v := by
      have hcomp := (LinearMap.range (mulPairing F R lam)).subtype.linearIndependent_iff_of_injOn
        (Submodule.subtype_injective _).injOn |>.mpr b.linearIndependent
      simpa [v, Function.comp_def, hx] using hcomp
    let S0 := Submodule.span F (Set.range v)
    let b0 := Module.Basis.span hv_li
    obtain ⟨S1, hcompl⟩ := Submodule.exists_isCompl S0
    let proj := Submodule.projectionOnto S0 S1 hcompl
    let phi : Fin r → Module.Dual F (Module.Dual F R) := fun j ↦ (b0.coord j).comp proj
    have hy_ex : ∀ j : Fin r, ∃ y : R, Module.Dual.eval F R y = phi j :=
      fun j ↦ (Module.evalEquiv F R).surjective (phi j)
    choose y hy using hy_ex
    have hdelta : ∀ i j : Fin r, v i (y j) = if i = j then 1 else 0 := by
      intro i j
      have hmem : v i ∈ S0 := Submodule.subset_span ⟨i, rfl⟩
      have hproj : proj (v i) = ⟨v i, hmem⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hcompl hmem
      have hb0 : (⟨v i, hmem⟩ : S0) = b0 i := by simp [b0]
      calc
        v i (y j) = Module.Dual.eval F R (y j) (v i) := rfl
        _ = phi j (v i) := by rw [hy j]
        _ = b0.coord j ⟨v i, hmem⟩ := by simp [phi, hproj]
        _ = b0.coord j (b0 i) := by rw [hb0]
        _ = if i = j then 1 else 0 := by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, eq_comm]
    let lamK : Module.Dual K (K ⊗[F] R) := lam.baseChange K
    let vK : Fin r → Module.Dual K (K ⊗[F] R) :=
      fun i ↦ mulPairing K (K ⊗[F] R) lamK (1 ⊗ₜ[F] x i)
    have hdeltaK : ∀ i j : Fin r, vK i (1 ⊗ₜ[F] y j) = if i = j then (1 : K) else 0 := by
      intro i j
      simp only [vK, mulPairing_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        lamK, Module.Dual.baseChange_apply_tmul]
      rw [← mulPairing_apply F R lam (x i) (y j)]
      change (v i (y j)) • (1 : K) = if i = j then 1 else 0
      rw [hdelta i j]
      split_ifs <;> simp
    have hvK_li : LinearIndependent K vK := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have heval := congr_arg (fun f : Module.Dual K (K ⊗[F] R) ↦ f (1 ⊗ₜ[F] y j)) hc
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at heval
      simpa [hdeltaK] using heval
    let vKRange : Fin r → LinearMap.range (mulPairing K (K ⊗[F] R) lamK) :=
      fun i ↦ ⟨vK i, ⟨1 ⊗ₜ[F] x i, rfl⟩⟩
    have hvKR_li : LinearIndependent K vKRange :=
      ((LinearMap.range (mulPairing K (K ⊗[F] R) lamK)).subtype.linearIndependent_iff_of_injOn
        (Submodule.subtype_injective _).injOn).mp hvK_li
    have hr_leK : r ≤ Module.finrank K (LinearMap.range (mulPairing K (K ⊗[F] R) lamK)) := by
      simpa using hvKR_li.fintype_card_le_finrank
    exact le_trans hr_leK (finrank_pairing_le_maxPairingRank lamK)
  omega

private theorem tendsto_supermultiplicative_pow (a : ℕ → ℕ)
    (ha_pos : ∀ q : ℕ, 1 ≤ a q)
    (ha_mul : ∀ p q : ℕ, a p * a q ≤ a (p + q + 1))
    {C : ℝ} (hC_pos : 0 < C) (ha_le : ∀ q : ℕ, (a q : ℝ) ≤ C ^ (q + 1)) :
    BddAbove (Set.range fun q : ℕ ↦ (a q : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) ∧
      Filter.Tendsto (fun q : ℕ ↦ (a q : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
        Filter.atTop
        (nhds (⨆ q : ℕ, (a q : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))) := by
  let f : ℕ → ℝ := fun q ↦ (a q : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))
  have hf_pos : ∀ q : ℕ, 0 < f q := fun q ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (ha_pos q)) _
  have hf_le : ∀ q : ℕ, f q ≤ C := by
    intro q
    have hq_pos : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q)
    calc
      f q ≤ (C ^ (q + 1)) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (ha_le q) (by positivity)
      _ = C := by
          rw [← Real.rpow_natCast C (q + 1), ← Real.rpow_mul hC_pos.le,
            mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hbdd : BddAbove (Set.range f) := ⟨C, by rintro _ ⟨q, rfl⟩; exact hf_le q⟩
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 1
    | q + 1 => (a q : ℝ)⁻¹
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := by
    intro n; cases n with | zero => norm_num [u] | succ q => simp [u]
  have hu_sub : Submultiplicative u := by
    intro m n
    cases m with
    | zero => simp [u]
    | succ p =>
        cases n with
        | zero => simp [u]
        | succ q =>
            have hadd : p + 1 + (q + 1) = (p + q + 1) + 1 := by omega
            rw [hadd]
            dsimp [u]
            rw [← mul_inv]
            have hpos : (0 : ℝ) < (a p : ℝ) * (a q : ℝ) :=
              mul_pos (Nat.cast_pos.mpr (ha_pos p)) (Nat.cast_pos.mpr (ha_pos q))
            exact inv_anti₀ hpos (by exact_mod_cast ha_mul p q)
  have hlim_tend := hu_sub.tendsto_lim hu_nonneg
  have hu_eq : ∀ q : ℕ, u (q + 1) ^ ((q + 1 : ℕ) : ℝ)⁻¹ = (f q)⁻¹ := by
    intro q; dsimp [u, f]; rw [Real.inv_rpow (Nat.cast_nonneg _), one_div]
  have hCinv_le : ∀ n ∈ Set.Ici (1 : ℕ), C⁻¹ ≤ u n ^ (n : ℝ)⁻¹ := by
    intro n hn
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Set.mem_Ici.mp hn))
    rw [hu_eq q]
    exact inv_anti₀ (hf_pos q) (hf_le q)
  have hnonempty : ((fun n : ℕ ↦ u n ^ (n : ℝ)⁻¹) '' Set.Ici 1).Nonempty :=
    ⟨u 1 ^ ((1 : ℕ) : ℝ)⁻¹, 1, by simp, rfl⟩
  have hlim_pos : 0 < hu_sub.lim := by
    refine lt_of_lt_of_le (inv_pos.mpr hC_pos) (le_csInf hnonempty ?_)
    rintro _ ⟨n, hn, rfl⟩
    exact hCinv_le n hn
  have hlim_eq : hu_sub.lim = (⨆ q : ℕ, f q)⁻¹ := by
    apply le_antisymm
    · have hsup_pos : 0 < ⨆ q : ℕ, f q := lt_of_lt_of_le (hf_pos 0) (le_ciSup hbdd 0)
      rw [le_inv_comm₀ hlim_pos hsup_pos]
      refine ciSup_le fun q ↦ ?_
      have hq : hu_sub.lim ≤ u (q + 1) ^ ((q + 1 : ℕ) : ℝ)⁻¹ :=
        hu_sub.lim_le_rpow hu_nonneg (Nat.succ_ne_zero q)
      rw [hu_eq q] at hq
      exact (le_inv_comm₀ hlim_pos (hf_pos q)).mp hq
    · refine le_csInf hnonempty ?_
      rintro _ ⟨n, hn, rfl⟩
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Set.mem_Ici.mp hn))
      dsimp only
      rw [hu_eq q]
      exact inv_anti₀ (hf_pos q) (le_ciSup hbdd q)
  have htend_inv : Filter.Tendsto (fun n : ℕ ↦ (u n ^ (n : ℝ)⁻¹)⁻¹)
      Filter.atTop (nhds (⨆ q : ℕ, f q)) := by
    have hinv := (continuousAt_inv₀ hlim_pos.ne').tendsto.comp hlim_tend
    rwa [hlim_eq, inv_inv] at hinv
  have htend_shift : Filter.Tendsto (fun q : ℕ ↦ (u (q + 1) ^ ((q + 1 : ℕ) : ℝ)⁻¹)⁻¹)
      Filter.atTop (nhds (⨆ q : ℕ, f q)) :=
    htend_inv.comp (Filter.tendsto_add_atTop_nat 1)
  have hcongr : (fun q : ℕ ↦ (u (q + 1) ^ ((q + 1 : ℕ) : ℝ)⁻¹)⁻¹) = f := by
    ext q; rw [hu_eq q, inv_inv]
  rw [hcongr] at htend_shift
  exact ⟨hbdd, htend_shift⟩

private theorem regPairingRank_sup_aux (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] [Nontrivial R] :
    BddAbove (Set.range fun q : ℕ ↦
        (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) ∧
      Filter.Tendsto
        (fun q : ℕ ↦
          (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
        Filter.atTop
        (nhds (⨆ q : ℕ,
          (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))) := by
  have hpos_R : 0 < Module.finrank F R := Module.finrank_pos_iff.mpr inferInstance
  exact tendsto_supermultiplicative_pow
    (fun q ↦ maxPairingRank F (tensorPowSucc F R q))
    (fun _ ↦ one_le_maxPairingRank)
    (fun p q ↦ maxPairingRank_tensorPowSucc_supermul F R p q)
    (C := (Module.finrank F R : ℝ)) (Nat.cast_pos.mpr hpos_R)
    (fun q ↦ by
      have hle := maxPairingRank_le_finrank (F := F) (R := tensorPowSucc F R q)
      rw [finrank_tensorPowSucc] at hle
      exact_mod_cast hle)

/-- **Convergence of regularized pairing rank (`prop:faithfulregg`)**:
for every finite-dimensional nonzero commutative $F$-algebra $R$, the sequence
$g_{\mathbb{F}}(R^{\otimes (q+1)})^{1/(q+1)}$ converges to `regPairingRank F R`. -/
theorem tendsto_regPairingRank (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] [Nontrivial R] :
    Filter.Tendsto
      (fun q : ℕ ↦ (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (regPairingRank F R)) := by
  have hres := regPairingRank_sup_aux F R
  rw [regPairingRank_eq_of_tendsto hres.2]; exact hres.2

/-- The regularized pairing rank equals the supremum over tensor powers:
$\widetilde{g}_{\mathbb{F}}(R) = \sup_{q \ge 0} g_{\mathbb{F}}(R^{\otimes (q+1)})^{1/(q+1)}$. -/
theorem regPairingRank_eq_iSup (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] [Nontrivial R] :
    regPairingRank F R =
      ⨆ q : ℕ, (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
  regPairingRank_eq_of_tendsto (regPairingRank_sup_aux F R).2

/-- **Lower bound on regularized pairing rank (`prop:faithfulregg`)**:
$g_{\mathbb{F}}(R) \le \widetilde{g}_{\mathbb{F}}(R)$. -/
theorem maxPairingRank_le_regPairingRank (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] [Nontrivial R] :
    (maxPairingRank F R : ℝ) ≤ regPairingRank F R := by
  rw [regPairingRank_eq_iSup]
  have h0 : (maxPairingRank F R : ℝ) =
      (maxPairingRank F (tensorPowSucc F R 0) : ℝ) ^ (1 / ((0 + 1 : ℕ) : ℝ)) := by
    rw [maxPairingRank_tensorPowSucc_zero]; simp
  rw [h0]
  exact le_ciSup (regPairingRank_sup_aux F R).1 0

/-- **Upper bound on regularized pairing rank (`prop:faithfulregg`)**:
for every field $\mathbb{F}$, if $R$ acts faithfully on a finite-dimensional space $V$,
then $\widetilde{g}_{\mathbb{F}}(R) \le \dim_{\mathbb{F}} V$. -/
theorem regPairingRank_le_finrank_of_faithful {F R V : Type*} [Field F]
    [CommRing R] [Algebra F R] [FiniteDimensional F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [FiniteDimensional F V] (hfaith : IsFaithfulAction F R V) :
    regPairingRank F R ≤ Module.finrank F V := by
  by_cases hR : Nontrivial R
  · rw [regPairingRank_eq_iSup]
    refine ciSup_le fun q ↦ ?_
    let _ := (modTensorPowModuleBundle F R V q).1
    let _ := (modTensorPowModuleBundle F R V q).2
    have hle := maxPairingRank_le_finrank_of_faithful (isFaithfulAction_tensorPowSucc hfaith q)
    rw [finrank_modTensorPow] at hle
    have hleR : (maxPairingRank F (tensorPowSucc F R q) : ℝ) ≤
        ((Module.finrank F V : ℝ)) ^ (q + 1) := by exact_mod_cast hle
    have hq_pos : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q)
    calc
      (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))
          ≤ (((Module.finrank F V : ℝ)) ^ (q + 1)) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hleR (by positivity)
      _ = (Module.finrank F V : ℝ) := by
          rw [← Real.rpow_natCast (Module.finrank F V : ℝ) (q + 1),
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  · rw [not_nontrivial_iff_subsingleton] at hR
    have hR0 : Module.finrank F R = 0 := Module.finrank_zero_of_subsingleton
    have hzero : ∀ q : ℕ, maxPairingRank F (tensorPowSucc F R q) = 0 := by
      intro q
      have hle := maxPairingRank_le_finrank (F := F) (R := tensorPowSucc F R q)
      rw [finrank_tensorPowSucc, hR0, zero_pow (Nat.succ_ne_zero q)] at hle
      omega
    have htend0 : Filter.Tendsto
        (fun q : ℕ ↦
          (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have hconst : (fun q : ℕ ↦
          (maxPairingRank F (tensorPowSucc F R q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) =
          fun _ ↦ 0 := by
        ext q; rw [hzero q, Nat.cast_zero, Real.zero_rpow (by positivity)]
      rw [hconst]; exact tendsto_const_nhds
    rw [regPairingRank_eq_of_tendsto htend0]
    exact Nat.cast_nonneg _

private theorem regMaxRank_sup_aux {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hS : S ≠ ⊥) :
    BddAbove (Set.range fun q : ℕ ↦
        (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) ∧
      Filter.Tendsto
        (fun q : ℕ ↦ (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
        Filter.atTop
        (nhds (⨆ q : ℕ,
          (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))) := by
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hrange_ne : LinearMap.range s₀ ≠ ⊥ := by
    intro hbot; apply hs₀_ne; ext u
    have hu : s₀ u ∈ LinearMap.range s₀ := ⟨u, rfl⟩
    rw [hbot, Submodule.mem_bot] at hu; exact hu
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
  have : Nontrivial (LinearMap.range s₀) := ⟨⟨⟨w₀, hw₀⟩, 0, by simp [hw₀_ne]⟩⟩
  have h1S : 1 ≤ maxRank S :=
    Nat.succ_le_of_lt (lt_of_lt_of_le (Module.finrank_pos_iff.mpr inferInstance) (le_maxRank hs₀))
  have hpos_W : 0 < Module.finrank F W := lt_of_lt_of_le h1S (maxRank_le_finrank_codomain S)
  have hpos_pow : ∀ q : ℕ, 1 ≤ maxRank (matSpaceTensorPow S q) := by
    intro q
    induction q with
    | zero => rw [maxRank_matSpaceTensorPow_zero]; exact h1S
    | succ q ih =>
        have hsup := maxRank_matSpaceTensorPow_supermul S q 0
        rw [maxRank_matSpaceTensorPow_zero] at hsup
        exact le_trans (Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.ne_of_gt ih) (Nat.ne_of_gt h1S))) hsup
  exact tendsto_supermultiplicative_pow
    (fun q ↦ maxRank (matSpaceTensorPow S q))
    hpos_pow
    (fun p q ↦ maxRank_matSpaceTensorPow_supermul S p q)
    (C := (Module.finrank F W : ℝ)) (Nat.cast_pos.mpr hpos_W)
    (fun q ↦ by
      have hle := maxRank_le_finrank_codomain (matSpaceTensorPow S q)
      rw [finrank_modTensorPow] at hle
      exact_mod_cast hle)

/-- Convergence of the regularized maximum rank for any nonzero matrix space $S \neq 0$. -/
theorem tendsto_regMaxRank {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hS : S ≠ ⊥) :
    Filter.Tendsto
      (fun q : ℕ ↦ (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (regMaxRank S)) := by
  have hres := regMaxRank_sup_aux hS
  rw [regMaxRank_eq_of_tendsto hres.2]
  exact hres.2

/-- The regularized maximum rank equals the supremum over tensor powers for $S \neq 0$. -/
theorem regMaxRank_eq_iSup {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hS : S ≠ ⊥) :
    regMaxRank S =
      ⨆ q : ℕ, (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
  regMaxRank_eq_of_tendsto (regMaxRank_sup_aux hS).2

/-- Lower bound $\mathrm{mrk}(S) \le \rho_{\mathbb{F}}(S)$ for any nonzero matrix space $S$. -/
theorem maxRank_le_regMaxRank {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hS : S ≠ ⊥) :
    (maxRank S : ℝ) ≤ regMaxRank S := by
  rw [regMaxRank_eq_iSup hS]
  have h0 : (maxRank S : ℝ) =
      (maxRank (matSpaceTensorPow S 0) : ℝ) ^ (1 / ((0 + 1 : ℕ) : ℝ)) := by
    rw [maxRank_matSpaceTensorPow_zero]; simp
  rw [h0]
  exact le_ciSup (regMaxRank_sup_aux hS).1 0

private theorem pairingSpace_congr_algEquiv {F R₁ R₂ : Type*} [Field F] [CommRing R₁]
    [Algebra F R₁] [CommRing R₂] [Algebra F R₂] (e : R₁ ≃ₐ[F] R₂) :
    (pairingSpace F R₁).map
      (e.toLinearEquiv.arrowCongr (Module.Dual.congr e.toLinearEquiv)).toLinearMap =
      pairingSpace F R₂ := by
  have hpt : ∀ (lam : Module.Dual F R₁),
      (e.toLinearEquiv.arrowCongr (Module.Dual.congr e.toLinearEquiv)) (mulPairing F R₁ lam) =
        mulPairing F R₂ (Module.Dual.congr e.toLinearEquiv lam) := by
    intro lam; ext x y
    simp [mulPairing_apply]
  ext s
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_pairingSpace_iff]
  constructor
  · rintro ⟨s₁, ⟨lam₁, rfl⟩, rfl⟩
    exact ⟨Module.Dual.congr e.toLinearEquiv lam₁, (hpt lam₁).symm⟩
  · rintro ⟨lam₂, rfl⟩
    refine ⟨mulPairing F R₁ ((Module.Dual.congr e.toLinearEquiv).symm lam₂),
      ⟨_, rfl⟩, ?_⟩
    rw [hpt, LinearEquiv.apply_symm_apply]

private def pairingSpaceTensorEquivBundle (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] :
    (q : ℕ) →
      Σ' (eU : modTensorPow F R q ≃ₗ[F] tensorPowSucc F R q)
         (eW : modTensorPow F (Module.Dual F R) q ≃ₗ[F] Module.Dual F (tensorPowSucc F R q)),
        (matSpaceTensorPow (pairingSpace F R) q).map (eU.arrowCongr eW).toLinearMap =
          pairingSpace F (tensorPowSucc F R q)
  | 0 =>
      let eU : modTensorPow F R 0 ≃ₗ[F] tensorPowSucc F R 0 :=
        (modTensorPowZeroEquiv F R).trans (tensorPowSuccZeroEquiv F R).symm.toLinearEquiv
      let eW : modTensorPow F (Module.Dual F R) 0 ≃ₗ[F] Module.Dual F (tensorPowSucc F R 0) :=
        (modTensorPowZeroEquiv F (Module.Dual F R)).trans
          (Module.Dual.congr (tensorPowSuccZeroEquiv F R).symm.toLinearEquiv)
      ⟨eU, eW, by
        rw [submodule_map_arrowCongr_trans, matSpaceTensorPow_zero_map,
          pairingSpace_congr_algEquiv]⟩
  | q + 1 =>
      let prev := pairingSpaceTensorEquivBundle F R q
      let u1 := modTensorPowStepEquiv F R q
      let u2 := TensorProduct.congr prev.1 (LinearEquiv.refl F R)
      let u3 := LinearEquiv.refl F (tensorPowSucc F R q ⊗[F] R)
      let u4 := (tensorPowSuccStepEquiv F R q).symm.toLinearEquiv
      let w1 := modTensorPowStepEquiv F (Module.Dual F R) q
      let w2 := TensorProduct.congr prev.2.1 (LinearEquiv.refl F (Module.Dual F R))
      let w3 := TensorProduct.dualDistribEquiv F (tensorPowSucc F R q) R
      let w4 := Module.Dual.congr (tensorPowSuccStepEquiv F R q).symm.toLinearEquiv
      ⟨u1.trans (u2.trans (u3.trans u4)), w1.trans (w2.trans (w3.trans w4)), by
        have h1 := matSpaceTensorPow_succ_map (pairingSpace F R) q
        have h2 : (tensorMatSpace (matSpaceTensorPow (pairingSpace F R) q) (pairingSpace F R)).map
            (u2.arrowCongr w2).toLinearMap =
            tensorMatSpace (pairingSpace F (tensorPowSucc F R q)) (pairingSpace F R) := by
          rw [tensorMatSpace_congr_map, prev.2.2, submodule_map_arrowCongr_refl]
        have h3 := pairingSpace_tensorProduct_map F (tensorPowSucc F R q) R
        have h4 := pairingSpace_congr_algEquiv (tensorPowSuccStepEquiv F R q).symm
        have s1 := submodule_map_arrowCongr_trans u1 (u2.trans (u3.trans u4))
          w1 (w2.trans (w3.trans w4)) (matSpaceTensorPow (pairingSpace F R) (q + 1))
        have s2 := submodule_map_arrowCongr_trans u2 (u3.trans u4) w2 (w3.trans w4)
          (tensorMatSpace (matSpaceTensorPow (pairingSpace F R) q) (pairingSpace F R))
        have s3 := submodule_map_arrowCongr_trans u3 u4 w3 w4
          (tensorMatSpace (pairingSpace F (tensorPowSucc F R q)) (pairingSpace F R))
        exact s1.trans (by rw [h1]; exact s2.trans (by rw [h2]; exact s3.trans (by rw [h3, h4])))⟩

/-- The regularized maximum rank of the pairing space $S_R$ equals the regularized pairing rank:
$\rho_{\mathbb{F}}(S_R) = \widetilde{g}_{\mathbb{F}}(R)$. -/
theorem regMaxRank_pairingSpace_eq (F R : Type*) [Field F] [CommRing R] [Algebra F R]
    [FiniteDimensional F R] :
    regMaxRank (pairingSpace F R) = regPairingRank F R := by
  have hrank : ∀ q : ℕ, maxRank (matSpaceTensorPow (pairingSpace F R) q) =
      maxPairingRank F (tensorPowSucc F R q) := by
    intro q
    let b := pairingSpaceTensorEquivBundle F R q
    rw [maxPairingRank_def, ← b.2.2, maxRank_congr b.1 b.2.1]
  simp_rw [regMaxRank_def, regPairingRank_def, hrank]

end RegRank

end Papers.arxiv_2611_11550
