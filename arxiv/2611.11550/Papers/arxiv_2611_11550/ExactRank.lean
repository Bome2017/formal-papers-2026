module

public import Papers.arxiv_2611_11550.Defs
public import Papers.arxiv_2611_11550.FaithfulPairings
public import Papers.arxiv_2611_11550.SlopeFiltration

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Order.PiLex

/-!
# Exact Regularized Rank Formula for Symmetric Matrix Spaces

This file formalizes the half-rank lemma (`lem:halfrank`) from Section 3 and the exact
regularized rank formula (`prop:cover`, `thm:exactspace`, `cor:algebraexact`) from Section 5 of
`arXiv:2611.11550v1` (*Linear bound for commuting matrix algebra II* by Caihua Luo, Xu Song,
and Yilin Zeng, CC0 1.0). All results are proved under standard Lean axioms.

## Main Results

* `IsRatioBalanced.finrank_le_two_mul_maxRank` (`lem:halfrank`):
  a square ratio-balanced matrix space over an infinite field has `maxRank` at least half
  the ambient dimension.
* `maxRank_matSpaceTensorPow_le_of_blockUpperTriangular` &
  `SlopeFiltration.maxRank_matSpaceTensorPow_le` (`prop:cover`):
  upper bound on $\mathrm{mrk}(S^{\otimes (q+1)})$ via a row-column cover for block upper
  triangular matrix spaces with nondecreasing slopes.
* `regMaxRank_eq_of_isSymmetricMatSpace` (`thm:exactspace`):
  exact formula $\rho_{\mathbb{F}}(S) = \sum_i \sqrt{a_i b_i}$ for full-support symmetric
  matrix spaces over an infinite field.
* `regPairingRank_eq_sum_sqrt` (`cor:algebraexact`):
  exact formula $\widetilde{g}_{\mathbb{F}}(R) = \sum_i \sqrt{a_i b_i}$ for finite-dimensional
  commutative unital algebras over an infinite field.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open scoped TensorProduct

/-! ### Half-Rank Lemma (`lem:halfrank`) -/

section HalfRank

/-- **Half-rank lemma (`lem:halfrank`)**: if $T \subseteq \mathrm{Hom}_F(U, W)$ is
ratio-balanced over an infinite field $F$ and $\dim U = \dim W$, then
$\dim U \le 2\,\mathrm{mrk}(T)$. -/
theorem IsRatioBalanced.finrank_le_two_mul_maxRank {F U W : Type*} [Field F] [Infinite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {T : Submodule F (U →ₗ[F] W)} (hT : IsRatioBalanced T)
    (hdim : Module.finrank F U = Module.finrank F W) :
    Module.finrank F U ≤ 2 * maxRank T := by
  obtain ⟨M, hM, hmax⟩ := exists_mem_finrank_eq_maxRank T
  have himg : matSpaceImage T (LinearMap.ker M) ≤ LinearMap.range M := by
    rw [matSpaceImage_def, iSup₂_le_iff]
    intro t ht
    exact mem_range_of_ker_maxRank T hM hmax ht
  have hbal := ((isRatioBalanced_iff_nat T).mp hT).2.2 (LinearMap.ker M)
  rw [← hdim] at hbal
  have hker_le_img : Module.finrank F (LinearMap.ker M) ≤
      Module.finrank F (matSpaceImage T (LinearMap.ker M)) :=
    Nat.le_of_mul_le_mul_left hbal hT.finrank_domain_pos
  have hker_le_max : Module.finrank F (LinearMap.ker M) ≤ maxRank T := by
    rw [← hmax]
    exact hker_le_img.trans (Submodule.finrank_mono himg)
  have hrk := LinearMap.finrank_range_add_finrank_ker M
  rw [hmax] at hrk
  omega

/-- Real-valued half-rank lower bound $\dim U / 2 \le \mathrm{mrk}(T)$ (`lem:halfrank`). -/
theorem IsRatioBalanced.finrank_div_two_le_maxRank {F U W : Type*} [Field F] [Infinite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {T : Submodule F (U →ₗ[F] W)} (hT : IsRatioBalanced T)
    (hdim : Module.finrank F U = Module.finrank F W) :
    (Module.finrank F U : ℝ) / 2 ≤ (maxRank T : ℝ) := by
  have hle : (Module.finrank F U : ℝ) ≤ 2 * (maxRank T : ℝ) := by
    exact_mod_cast hT.finrank_le_two_mul_maxRank hdim
  linarith

end HalfRank

/-! ### Flag Splitting and Tensor Power Block Decomposition -/

section BlockDecomposition

private def blockQuotCastSuccEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (flag : Fin (n + 2) → Submodule F V) (hmono : Monotone flag) (i : Fin n) :
    let K := flag (Fin.last n).castSucc
    let flagK : Fin (n + 1) → Submodule F K := fun j ↦ (flag j.castSucc).comap K.subtype
    blockQuot flagK i ≃ₗ[F] blockQuot flag i.castSucc := by
  intro K flagK
  have hi_le : flag i.castSucc.succ ≤ K :=
    hmono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt i.isLt))
  let toFun0 : flagK i.succ →ₗ[F] blockQuot flag i.castSucc :=
    { toFun := fun x ↦ Submodule.Quotient.mk ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker0 : (flagK i.castSucc).comap (flagK i.succ).subtype ≤ LinearMap.ker toFun0 := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  let toFun : blockQuot flagK i →ₗ[F] blockQuot flag i.castSucc :=
    ((flagK i.castSucc).comap (flagK i.succ).subtype).liftQ toFun0 hker0
  have hinj : Function.Injective toFun := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rw [LinearMap.mem_ker] at hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    have hmem : (⟨x.1.1, x.2⟩ : flag i.castSucc.succ) ∈
        (flag i.castSucc.castSucc).comap (flag i.castSucc.succ).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    exact hmem
  have hsurj : Function.Surjective toFun := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk ⟨⟨x, hi_le hx⟩, hx⟩, rfl⟩
  exact LinearEquiv.ofBijective toFun ⟨hinj, hsurj⟩

private theorem blockQuotCastSuccEquiv_apply_mk {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (flag : Fin (n + 2) → Submodule F V) (hmono : Monotone flag)
    (i : Fin n) (x : (flag i.castSucc.succ).comap (flag (Fin.last n).castSucc).subtype) :
    blockQuotCastSuccEquiv flag hmono i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1.1, x.2⟩ := rfl

private def flagSplitEquivAux {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] :
    ∀ (n : ℕ) (flag : Fin (n + 1) → Submodule F V),
      Monotone flag → flag 0 = ⊥ → flag (Fin.last n) = ⊤ →
      Σ' (e : V ≃ₗ[F] (i : Fin n) → blockQuot flag i),
        (∀ (j : Fin (n + 1)) (v : V),
          v ∈ flag j ↔ ∀ i : Fin n, j.val ≤ i.val → e v i = 0) ∧
        (∀ (i : Fin n) (x : flag i.succ),
          e x.1 i = Submodule.Quotient.mk x)
  | 0, flag, _, h0, hlast => by
      have hsub : ∀ v : V, v = 0 := fun v ↦ by
        have hv : v ∈ flag (Fin.last 0) := hlast ▸ Submodule.mem_top
        rw [show Fin.last 0 = (0 : Fin 1) from rfl, h0, Submodule.mem_bot] at hv
        exact hv
      let e : V ≃ₗ[F] ((i : Fin 0) → blockQuot flag i) :=
        { toFun := fun _ i ↦ i.elim0
          invFun := fun _ ↦ 0
          left_inv := fun v ↦ (hsub v).symm
          right_inv := fun f ↦ funext fun i ↦ i.elim0
          map_add' := fun _ _ ↦ funext fun i ↦ i.elim0
          map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0 }
      refine ⟨e, fun j v ↦ ?_, fun i ↦ i.elim0⟩
      rw [hsub v]
      exact ⟨fun _ i ↦ i.elim0, fun _ ↦ Submodule.zero_mem _⟩
  | n + 1, flag, hmono, h0, hlast => by
      let K : Submodule F V := flag (Fin.last n).castSucc
      have hexC := Submodule.exists_isCompl K
      let C : Submodule F V := Classical.choose hexC
      have hcompl : IsCompl K C := Classical.choose_spec hexC
      let eKC : V ≃ₗ[F] K × C := (Submodule.prodEquivOfIsCompl K C hcompl).symm
      let flagK : Fin (n + 1) → Submodule F K := fun j ↦ (flag j.castSucc).comap K.subtype
      have hK_mono : Monotone flagK := fun a b hab ↦
        Submodule.comap_mono (hmono (Fin.castSucc_le_castSucc_iff.mpr hab))
      have hK0 : flagK 0 = ⊥ := by
        simp [flagK, h0]
      have hKlast : flagK (Fin.last n) = ⊤ := by
        ext k
        exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ k.2⟩
      obtain ⟨eK, hK_mem, hK_mk⟩ := flagSplitEquivAux n flagK hK_mono hK0 hKlast
      let fLast : C →ₗ[F] blockQuot flag (Fin.last n) :=
        { toFun := fun c ↦ Submodule.Quotient.mk ⟨c.1, hlast ▸ Submodule.mem_top⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hfLast_inj : Function.Injective fLast := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        rw [LinearMap.mem_ker] at hc
        change (Submodule.Quotient.mk ⟨c.1, hlast ▸ Submodule.mem_top⟩ :
          blockQuot flag (Fin.last n)) = 0 at hc
        have hcK : (⟨c.1, hlast ▸ Submodule.mem_top⟩ : flag (Fin.last (n + 1))) ∈
            (flag (Fin.last n).castSucc).comap (flag (Fin.last (n + 1))).subtype :=
          (Submodule.Quotient.mk_eq_zero _).mp hc
        have hcBot : c.1 ∈ K ⊓ C := ⟨hcK, c.2⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hcBot
        exact Subtype.ext hcBot
      have hfLast_surj : Function.Surjective fLast := by
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        refine ⟨(eKC x.1).2, ?_⟩
        have hxkc : x.1 = (eKC x.1).1.1 + (eKC x.1).2.1 :=
          ((Submodule.prodEquivOfIsCompl K C hcompl).apply_symm_apply x.1).symm
        change Submodule.Quotient.mk ⟨(eKC x.1).2.1, _⟩ = Submodule.Quotient.mk x
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype]
        change (eKC x.1).2.1 - x.1 ∈ K
        have hdiff : (eKC x.1).2.1 - x.1 = -(eKC x.1).1.1 := by
          calc (eKC x.1).2.1 - x.1
              = (eKC x.1).2.1 - ((eKC x.1).1.1 + (eKC x.1).2.1) := congrArg (_ - ·) hxkc
            _ = -(eKC x.1).1.1 := by abel
        rw [hdiff]
        exact K.neg_mem (eKC x.1).1.2
      let eLast : C ≃ₗ[F] blockQuot flag (Fin.last n) :=
        LinearEquiv.ofBijective fLast ⟨hfLast_inj, hfLast_surj⟩
      let eBlock : ∀ i : Fin n, blockQuot flagK i ≃ₗ[F] blockQuot flag i.castSucc :=
        fun i ↦ blockQuotCastSuccEquiv flag hmono i
      let eProd : (K × C) ≃ₗ[F] ((i : Fin (n + 1)) → blockQuot flag i) :=
        { toFun := fun kc ↦
            Fin.snoc (fun i : Fin n ↦ eBlock i (eK kc.1 i)) (eLast kc.2)
          invFun := fun g ↦
            (eK.symm (fun i : Fin n ↦ (eBlock i).symm (g i.castSucc)),
              eLast.symm (g (Fin.last n)))
          left_inv := fun ⟨k, c⟩ ↦ by
            ext1
            · apply eK.injective
              rw [eK.apply_symm_apply]
              ext i
              simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun g ↦ by
            ext i
            induction i using Fin.lastCases with
            | last => simp [Fin.snoc_last]
            | cast j => simp [Fin.snoc_castSucc]
          map_add' := fun ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ ↦ by
            ext i
            induction i using Fin.lastCases with
            | last => simp [Fin.snoc_last]
            | cast j => simp [Fin.snoc_castSucc]
          map_smul' := fun r ⟨k, c⟩ ↦ by
            ext i
            induction i using Fin.lastCases with
            | last => simp [Fin.snoc_last]
            | cast j => simp [Fin.snoc_castSucc] }
      let e : V ≃ₗ[F] ((i : Fin (n + 1)) → blockQuot flag i) := eKC.trans eProd
      have he_last : ∀ v : V, e v (Fin.last n) = eLast (eKC v).2 := fun v ↦ by
        simp [e, eProd, Fin.snoc_last]
      have he_cast : ∀ (v : V) (i : Fin n),
          e v i.castSucc = eBlock i (eK (eKC v).1 i) := fun v i ↦ by
        simp [e, eProd, Fin.snoc_castSucc]
      have heKC_add : ∀ v : V, (eKC v).1.1 + (eKC v).2.1 = v := fun v ↦
        (Submodule.prodEquivOfIsCompl K C hcompl).apply_symm_apply v
      have hc0_of_mem_K : ∀ {v : V} (hv : v ∈ K),
          (eKC v).2 = 0 ∧ (eKC v).1 = ⟨v, hv⟩ := by
        intro v hv
        have heq : eKC v = (⟨v, hv⟩, 0) := by
          apply eKC.symm.injective
          rw [eKC.symm_apply_apply]
          change v = v + (0 : V)
          exact (add_zero v).symm
        exact ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
      refine ⟨e, fun j v ↦ ?_, fun i x ↦ ?_⟩
      · induction j using Fin.lastCases with
        | last =>
            rw [hlast]
            refine ⟨fun _ i hi ↦ ?_, fun _ ↦ Submodule.mem_top⟩
            have hlt : i.val < n + 1 := i.isLt
            change (n + 1 : ℕ) ≤ i.val at hi
            omega
        | cast j₀ =>
            have hjK : flag j₀.castSucc ≤ K := hmono (Fin.castSucc_le_castSucc_iff.mpr j₀.is_le)
            constructor
            · intro hv i hi
              have hvK : v ∈ K := hjK hv
              obtain ⟨hc0, hk⟩ := hc0_of_mem_K hvK
              induction i using Fin.lastCases with
              | last => rw [he_last, hc0, map_zero]
              | cast i₀ =>
                  rw [he_cast, hk]
                  have hk_mem : (⟨v, hvK⟩ : K) ∈ flagK j₀ := hv
                  rw [(hK_mem j₀ ⟨v, hvK⟩).mp hk_mem i₀ (by simpa using hi), map_zero]
            · intro hzero
              have hlast0 : eLast (eKC v).2 = 0 := by
                rw [← he_last]
                exact hzero (Fin.last n) (by simp; omega)
              have hc0 : (eKC v).2 = 0 := eLast.injective (by simpa using hlast0)
              have hvK : v ∈ K := by
                rw [← heKC_add v, hc0, Submodule.coe_zero, add_zero]
                exact (eKC v).1.2
              have hk_mem : (eKC v).1 ∈ flagK j₀ := by
                rw [hK_mem]
                intro i₀ hi₀
                have hci := hzero i₀.castSucc (by simpa using hi₀)
                rw [he_cast] at hci
                exact (eBlock i₀).injective (by simpa using hci)
              have hv_eq : v = (eKC v).1.1 := by
                conv_lhs => rw [← heKC_add v, hc0, Submodule.coe_zero, add_zero]
              rw [hv_eq]
              exact hk_mem
      · induction i using Fin.lastCases with
        | last =>
            rw [he_last]
            change Submodule.Quotient.mk ⟨(eKC x.1).2.1, _⟩ = Submodule.Quotient.mk x
            rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
              Submodule.mem_comap, Submodule.coe_subtype]
            change (eKC x.1).2.1 - x.1 ∈ K
            have hdiff : (eKC x.1).2.1 - x.1 = -(eKC x.1).1.1 := by
              calc (eKC x.1).2.1 - x.1
                  = (eKC x.1).2.1 - ((eKC x.1).1.1 + (eKC x.1).2.1) :=
                      congrArg (_ - ·) (heKC_add x.1).symm
                _ = -(eKC x.1).1.1 := by abel
            rw [hdiff]
            exact K.neg_mem (eKC x.1).1.2
        | cast i₀ =>
            have hxK : x.1 ∈ K := hmono (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt i₀.isLt)) x.2
            obtain ⟨_, hk⟩ := hc0_of_mem_K hxK
            rw [he_cast, hk]
            have hmk := hK_mk i₀ ⟨⟨x.1, hxK⟩, x.2⟩
            change eBlock i₀ (eK ⟨x.1, hxK⟩ i₀) = Submodule.Quotient.mk x
            rw [hmk, blockQuotCastSuccEquiv_apply_mk]

private theorem flagSplit_tri {F U W : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] {s : ℕ}
    {domFlag : Fin (s + 1) → Submodule F U} {codFlag : Fin (s + 1) → Submodule F W}
    (eU : U ≃ₗ[F] (i : Fin s) → blockQuot domFlag i)
    (heU_mem : ∀ (j : Fin (s + 1)) (u : U),
      u ∈ domFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eU u i = 0)
    (eW : W ≃ₗ[F] (i : Fin s) → blockQuot codFlag i)
    (heW_mem : ∀ (j : Fin (s + 1)) (w : W),
      w ∈ codFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eW w i = 0)
    {f : U →ₗ[F] W} (hf : ∀ j : Fin (s + 1), (domFlag j).map f ≤ codFlag j)
    {i j : Fin s} (hij : j < i) (x : blockQuot domFlag j) :
    eW (f (eU.symm (Pi.single j x))) i = 0 := by
  have hu : eU.symm (Pi.single j x) ∈ domFlag j.succ := by
    rw [heU_mem]
    intro k hk
    rw [eU.apply_symm_apply]
    have hkj : k ≠ j := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self j.val) hk)
    rw [Pi.single_eq_of_ne hkj]
  have hw : f (eU.symm (Pi.single j x)) ∈ codFlag j.succ := hf j.succ ⟨_, hu, rfl⟩
  rw [heW_mem] at hw
  exact hw i (Nat.succ_le_of_lt hij)

private theorem flagSplit_diag {F U W : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] {s : ℕ}
    {domFlag : Fin (s + 1) → Submodule F U} {codFlag : Fin (s + 1) → Submodule F W}
    (eU : U ≃ₗ[F] (i : Fin s) → blockQuot domFlag i)
    (heU_mem : ∀ (j : Fin (s + 1)) (u : U),
      u ∈ domFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eU u i = 0)
    (heU_mk : ∀ (i : Fin s) (x : domFlag i.succ), eU x.1 i = Submodule.Quotient.mk x)
    (eW : W ≃ₗ[F] (i : Fin s) → blockQuot codFlag i)
    (heW_mem : ∀ (j : Fin (s + 1)) (w : W),
      w ∈ codFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eW w i = 0)
    (heW_mk : ∀ (i : Fin s) (y : codFlag i.succ), eW y.1 i = Submodule.Quotient.mk y)
    {S : Submodule F (U →ₗ[F] W)} (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j))
    (f : S) (i : Fin s) (x : domFlag i.succ) :
    eW (f.1 (eU.symm (Pi.single i (Submodule.Quotient.mk x)))) i =
      blockMapHom S domFlag codFlag hcod i f (Submodule.Quotient.mk x) := by
  have hdiff_dom : eU.symm (Pi.single i (Submodule.Quotient.mk x)) - x.1 ∈ domFlag i.castSucc := by
    rw [heU_mem]
    intro k hk
    rw [map_sub, eU.apply_symm_apply, Pi.sub_apply]
    by_cases hki : k = i
    · subst hki
      rw [Pi.single_eq_same, heU_mk, sub_self]
    · have hik : i < k := lt_of_le_of_ne hk (Ne.symm hki)
      have hx_mem : x.1 ∈ domFlag i.succ := x.2
      rw [heU_mem] at hx_mem
      rw [Pi.single_eq_of_ne hki, hx_mem k (Nat.succ_le_of_lt hik), sub_zero]
  have hdiff_cod : f.1 (eU.symm (Pi.single i (Submodule.Quotient.mk x)) - x.1) ∈
      codFlag i.castSucc :=
    (hcod i.castSucc).symm ▸ apply_mem_matSpaceImage f.2 hdiff_dom
  rw [heW_mem] at hdiff_cod
  have hzero := hdiff_cod i (le_refl _)
  rw [map_sub, map_sub, Pi.sub_apply, sub_eq_zero] at hzero
  rw [hzero, heW_mk i ⟨f.1 x.1, (hcod i.succ).symm ▸ apply_mem_matSpaceImage f.2 x.2⟩,
    blockMapHom_apply_mk]

section WordTensor

universe u v

private def wordTensorBundle (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)] :
    (q : ℕ) → (Fin (q + 1) → Fin s) →
      Σ' (T : Type v) (a : AddCommGroup T), @Module F T _ a.toAddCommMonoid
  | 0, I => ⟨B (I 0), inferInstance, inferInstance⟩
  | q + 1, I =>
      let prev := wordTensorBundle F B q (Fin.init I)
      let _ := prev.2.1
      let _ := prev.2.2
      ⟨prev.1 ⊗[F] B (I (Fin.last (q + 1))),
        TensorProduct.addCommGroup, TensorProduct.leftModule⟩

private def wordTensor (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (q : ℕ) (I : Fin (q + 1) → Fin s) : Type v :=
  (wordTensorBundle F B q I).1

private instance instAddCommGroupWordTensor (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (q : ℕ) (I : Fin (q + 1) → Fin s) : AddCommGroup (wordTensor F B q I) :=
  (wordTensorBundle F B q I).2.1

private instance instModuleWordTensor (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (q : ℕ) (I : Fin (q + 1) → Fin s) : Module F (wordTensor F B q I) :=
  (wordTensorBundle F B q I).2.2

private def wordTensorZeroEquiv (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (I : Fin 1 → Fin s) :
    wordTensor F B 0 I ≃ₗ[F] B (I 0) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def wordTensorSuccEquiv (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (q : ℕ) (I : Fin (q + 2) → Fin s) :
    wordTensor F B (q + 1) I ≃ₗ[F]
      (wordTensor F B q (Fin.init I) ⊗[F] B (I (Fin.last (q + 1)))) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instFiniteDimensionalWordTensor (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    [∀ i, FiniteDimensional F (B i)] :
    (q : ℕ) → (I : Fin (q + 1) → Fin s) → FiniteDimensional F (wordTensor F B q I)
  | 0, I => (wordTensorZeroEquiv F B I).symm.finiteDimensional
  | q + 1, I =>
      let _ := instFiniteDimensionalWordTensor F B q (Fin.init I)
      let _ : FiniteDimensional F
          (wordTensor F B q (Fin.init I) ⊗[F] B (I (Fin.last (q + 1)))) :=
        Module.Finite.tensorProduct F (wordTensor F B q (Fin.init I)) (B (I (Fin.last (q + 1))))
      (wordTensorSuccEquiv F B q I).symm.finiteDimensional

private theorem finrank_wordTensor (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)] :
    ∀ (q : ℕ) (I : Fin (q + 1) → Fin s),
      Module.finrank F (wordTensor F B q I) = ∏ ν : Fin (q + 1), Module.finrank F (B (I ν))
  | 0, I => by
      rw [(wordTensorZeroEquiv F B I).finrank_eq]
      simp
  | q + 1, I => by
      have : Module.Free F (wordTensor F B q (Fin.init I)) := Module.Free.of_divisionRing F _
      have : Module.Free F (B (I (Fin.last (q + 1)))) := Module.Free.of_divisionRing F _
      rw [(wordTensorSuccEquiv F B q I).finrank_eq, Module.finrank_tensorProduct,
        finrank_wordTensor F B q (Fin.init I)]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      rfl

private def wordTensorStepCongr (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    {q : ℕ} {I₀ I₀' : Fin (q + 1) → Fin s} {i i' : Fin s}
    (hI : I₀ = I₀') (hi : i = i') :
    (wordTensor F B q I₀ ⊗[F] B i) ≃ₗ[F] (wordTensor F B q I₀' ⊗[F] B i') := by
  subst hI; subst hi; exact LinearEquiv.refl F _

private theorem wordTensorStepCongr_apply (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    {q : ℕ} {I₀ I₀' : Fin (q + 1) → Fin s} {i i' : Fin s}
    (hI : I₀ = I₀') (hi : i = i') (x : wordTensor F B q I₀ ⊗[F] B i) :
    HEq (wordTensorStepCongr F B hI hi x) x := by
  subst hI; subst hi; rfl

private def piSnocWordEquiv (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)] (q : ℕ) :
    ((I₀ : Fin (q + 1) → Fin s) → (i : Fin s) → wordTensor F B q I₀ ⊗[F] B i) ≃ₗ[F]
      ((I : Fin (q + 2) → Fin s) → wordTensor F B (q + 1) I) :=
  { toFun := fun f I ↦ (wordTensorSuccEquiv F B q I).symm (f (Fin.init I) (I (Fin.last (q + 1))))
    invFun := fun g I₀ i ↦
      let hI₀ : Fin.init (Fin.snoc (α := fun _ ↦ Fin s) I₀ i) = I₀ := by simp
      let hi₀ : Fin.snoc (α := fun _ ↦ Fin s) I₀ i (Fin.last (q + 1)) = i := by simp
      wordTensorStepCongr F B hI₀ hi₀
        (wordTensorSuccEquiv F B q (Fin.snoc I₀ i) (g (Fin.snoc I₀ i)))
    left_inv := fun f ↦ by
      ext I₀ i
      apply eq_of_heq
      refine (wordTensorStepCongr_apply F B _ _ _).trans ?_
      dsimp only
      have hheq : ∀ (I₀' : Fin (q + 1) → Fin s) (i' : Fin s),
          I₀' = I₀ → i' = i → HEq (f I₀' i') (f I₀ i) := by
        rintro _ _ rfl rfl; rfl
      have hI₀ : Fin.init (Fin.snoc (α := fun _ ↦ Fin s) I₀ i) = I₀ := by simp
      have hi₀ : Fin.snoc (α := fun _ ↦ Fin s) I₀ i (Fin.last (q + 1)) = i := by simp
      exact hheq _ _ hI₀ hi₀
    right_inv := fun g ↦ by
      ext I
      apply (wordTensorSuccEquiv F B q I).injective
      rw [(wordTensorSuccEquiv F B q I).apply_symm_apply]
      apply eq_of_heq
      refine (wordTensorStepCongr_apply F B _ _ _).trans ?_
      have hheq : ∀ J : Fin (q + 2) → Fin s, J = I →
          HEq (wordTensorSuccEquiv F B q J (g J)) (wordTensorSuccEquiv F B q I (g I)) := by
        rintro _ rfl; rfl
      exact hheq _ (Fin.snoc_init_self I)
    map_add' := fun f₁ f₂ ↦ by ext I; simp [map_add]
    map_smul' := fun c f ↦ by ext I; simp [map_smul] }

private def piFinOneEquiv (F : Type u) {s : ℕ} (B : Fin s → Type v)
    [Field F] [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)] :
    ((i : Fin s) → B i) ≃ₗ[F] ((I : Fin 1 → Fin s) → wordTensor F B 0 I) where
  toFun f I := (wordTensorZeroEquiv F B I).symm (f (I 0))
  invFun g i := wordTensorZeroEquiv F B (fun _ ↦ i) (g (fun _ ↦ i))
  left_inv f := by ext i; simp
  right_inv g := by
    ext I
    apply (wordTensorZeroEquiv F B I).injective
    rw [(wordTensorZeroEquiv F B I).apply_symm_apply]
    have heq : (fun _ : Fin 1 ↦ I 0) = I := funext fun ν ↦ by fin_cases ν; rfl
    apply eq_of_heq
    have hheq : ∀ J : Fin 1 → Fin s, J = I →
        HEq (wordTensorZeroEquiv F B J (g J)) (wordTensorZeroEquiv F B I (g I)) := by
      rintro _ rfl; rfl
    exact hheq _ heq
  map_add' f₁ f₂ := by ext I; simp [map_add]
  map_smul' c f := by ext I; simp [map_smul]

private def tensorPowBlockEquiv {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    {s : ℕ} {B : Fin s → Type v} [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (e : V ≃ₗ[F] (i : Fin s) → B i) :
    (q : ℕ) → modTensorPow F V q ≃ₗ[F] ((I : Fin (q + 1) → Fin s) → wordTensor F B q I)
  | 0 => e.trans (piFinOneEquiv F B)
  | q + 1 =>
      let prev := tensorPowBlockEquiv e q
      (TensorProduct.congr prev e).trans
        ((TensorProduct.piLeft F _ _).trans
          ((LinearEquiv.piCongrRight fun _ ↦ TensorProduct.piRight F F _ _).trans
            (piSnocWordEquiv F B q)))

private theorem tensorPowBlockEquiv_zero_single {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {s : ℕ} {B : Fin s → Type v}
    [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (e : V ≃ₗ[F] (i : Fin s) → B i) (I : Fin 1 → Fin s) (x : wordTensor F B 0 I) :
    (tensorPowBlockEquiv e 0).symm (Pi.single I x) =
      e.symm (Pi.single (I 0) (wordTensorZeroEquiv F B I x)) := by
  apply (tensorPowBlockEquiv e 0).injective
  rw [(tensorPowBlockEquiv e 0).apply_symm_apply]
  ext J
  apply (wordTensorZeroEquiv F B J).injective
  have h0 : wordTensorZeroEquiv F B J
      ((tensorPowBlockEquiv e 0) (e.symm (Pi.single (I 0) (wordTensorZeroEquiv F B I x))) J) =
      e (e.symm (Pi.single (I 0) (wordTensorZeroEquiv F B I x))) (J 0) := by
    change wordTensorZeroEquiv F B J ((wordTensorZeroEquiv F B J).symm _) = _
    exact (wordTensorZeroEquiv F B J).apply_symm_apply _
  rw [h0, e.apply_symm_apply]
  by_cases hIJ : J = I
  · subst hIJ
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have h0' : J 0 ≠ I 0 := fun heq ↦ hIJ (funext fun ν ↦ by fin_cases ν; exact heq)
    rw [Pi.single_eq_of_ne hIJ, map_zero, Pi.single_eq_of_ne h0']

private theorem tensorPowBlockEquiv_succ_tmul {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {s : ℕ} {B : Fin s → Type v}
    [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (e : V ≃ₗ[F] (i : Fin s) → B i) (q : ℕ) (a : modTensorPow F V q) (b : V)
    (I : Fin (q + 2) → Fin s) :
    wordTensorSuccEquiv F B q I
      (tensorPowBlockEquiv e (q + 1) (a ⊗ₜ[F] b : modTensorPow F V q ⊗[F] V) I) =
      (tensorPowBlockEquiv e q a (Fin.init I)) ⊗ₜ[F] (e b (I (Fin.last (q + 1)))) := by
  have h1 : tensorPowBlockEquiv e (q + 1) (a ⊗ₜ[F] b : modTensorPow F V q ⊗[F] V) I =
      (wordTensorSuccEquiv F B q I).symm
        ((tensorPowBlockEquiv e q a (Fin.init I)) ⊗ₜ[F] (e b (I (Fin.last (q + 1))))) := by
    change (piSnocWordEquiv F B q
      (LinearEquiv.piCongrRight (fun x ↦ TensorProduct.piRight F F (wordTensor F B q x) B)
        (TensorProduct.piLeft F ((i : Fin s) → B i) (wordTensor F B q)
          ((tensorPowBlockEquiv e q a) ⊗ₜ[F] (e b))))) I = _
    simp [TensorProduct.piLeft, piSnocWordEquiv]
  rw [h1, (wordTensorSuccEquiv F B q I).apply_symm_apply]

private theorem tensorPowBlockEquiv_succ_symm_single {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {s : ℕ} {B : Fin s → Type v}
    [∀ i, AddCommGroup (B i)] [∀ i, Module F (B i)]
    (e : V ≃ₗ[F] (i : Fin s) → B i) (q : ℕ) (J : Fin (q + 2) → Fin s)
    (x : wordTensor F B q (Fin.init J)) (y : B (J (Fin.last (q + 1)))) :
    (tensorPowBlockEquiv e (q + 1)).symm
        (Pi.single J ((wordTensorSuccEquiv F B q J).symm (x ⊗ₜ[F] y))) =
      (((tensorPowBlockEquiv e q).symm (Pi.single (Fin.init J) x)) ⊗ₜ[F]
        (e.symm (Pi.single (J (Fin.last (q + 1))) y)) : modTensorPow F V q ⊗[F] V) := by
  apply (tensorPowBlockEquiv e (q + 1)).injective
  rw [(tensorPowBlockEquiv e (q + 1)).apply_symm_apply]
  ext I
  apply (wordTensorSuccEquiv F B q I).injective
  rw [tensorPowBlockEquiv_succ_tmul, (tensorPowBlockEquiv e q).apply_symm_apply,
    e.apply_symm_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same,
      (wordTensorSuccEquiv F B q I).apply_symm_apply]
  · have hne : Fin.init I ≠ Fin.init J ∨ I (Fin.last (q + 1)) ≠ J (Fin.last (q + 1)) := by
      by_contra hnot
      push Not at hnot
      apply hIJ
      funext ν
      induction ν using Fin.lastCases with
      | last => exact hnot.2
      | cast μ => exact congrFun hnot.1 μ
    rw [Pi.single_eq_of_ne hIJ, map_zero]
    rcases hne with h1 | h2
    · rw [Pi.single_eq_of_ne h1, TensorProduct.zero_tmul]
    · rw [Pi.single_eq_of_ne h2, TensorProduct.tmul_zero]

end WordTensor

private def blockProj {F : Type*} [Field F] {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    {M₁ : ι₁ → Type*} [∀ j, AddCommGroup (M₁ j)] [∀ j, Module F (M₁ j)]
    {M₂ : ι₂ → Type*} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module F (M₂ i)]
    (f : (∀ j, M₁ j) →ₗ[F] (∀ i, M₂ i)) (i : ι₂) (j : ι₁) : M₁ j →ₗ[F] M₂ i :=
  (LinearMap.proj i).comp (f.comp (LinearMap.single F M₁ j))

@[simp]
private theorem blockProj_apply {F : Type*} [Field F] {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    {M₁ : ι₁ → Type*} [∀ j, AddCommGroup (M₁ j)] [∀ j, Module F (M₁ j)]
    {M₂ : ι₂ → Type*} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module F (M₂ i)]
    (f : (∀ j, M₁ j) →ₗ[F] (∀ i, M₂ i)) (i : ι₂) (j : ι₁) (x : M₁ j) :
    blockProj f i j x = f (Pi.single j x) i := rfl

@[simp]
private theorem blockProj_add {F : Type*} [Field F] {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    {M₁ : ι₁ → Type*} [∀ j, AddCommGroup (M₁ j)] [∀ j, Module F (M₁ j)]
    {M₂ : ι₂ → Type*} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module F (M₂ i)]
    (f g : (∀ j, M₁ j) →ₗ[F] (∀ i, M₂ i)) (i : ι₂) (j : ι₁) :
    blockProj (f + g) i j = blockProj f i j + blockProj g i j := by
  ext x; simp

@[simp]
private theorem blockProj_smul {F : Type*} [Field F] {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    {M₁ : ι₁ → Type*} [∀ j, AddCommGroup (M₁ j)] [∀ j, Module F (M₁ j)]
    {M₂ : ι₂ → Type*} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module F (M₂ i)]
    (c : F) (f : (∀ j, M₁ j) →ₗ[F] (∀ i, M₂ i)) (i : ι₂) (j : ι₁) :
    blockProj (c • f) i j = c • blockProj f i j := by
  ext x; simp

@[simp]
private theorem blockProj_zero {F : Type*} [Field F] {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    {M₁ : ι₁ → Type*} [∀ j, AddCommGroup (M₁ j)] [∀ j, Module F (M₁ j)]
    {M₂ : ι₂ → Type*} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module F (M₂ i)]
    (i : ι₂) (j : ι₁) :
    blockProj (0 : (∀ j, M₁ j) →ₗ[F] (∀ i, M₂ i)) i j = 0 := by
  ext x; simp

private theorem blockProj_sum_apply {F : Type*} [Field F] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁]
    {M₁ : ι₁ → Type*} [∀ j, AddCommGroup (M₁ j)] [∀ j, Module F (M₁ j)]
    {M₂ : ι₂ → Type*} [∀ i, AddCommGroup (M₂ i)] [∀ i, Module F (M₂ i)]
    (f : (∀ j, M₁ j) →ₗ[F] (∀ i, M₂ i)) (u : ∀ j, M₁ j) (i : ι₂) :
    f u i = ∑ j : ι₁, blockProj f i j (u j) := by
  have hu : u = ∑ j : ι₁, Pi.single j (u j) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne (Ne.symm hb)]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hu, map_sum]
  simp [Finset.sum_apply]

universe u' v₁ v₂

private theorem blockProj_tensorPow_zero {F : Type u'} {U : Type v₁} {W : Type v₂} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    {s : ℕ} {B_U : Fin s → Type v₁} {B_W : Fin s → Type v₂}
    [∀ i, AddCommGroup (B_U i)] [∀ i, Module F (B_U i)]
    [∀ i, AddCommGroup (B_W i)] [∀ i, Module F (B_W i)]
    (eU : U ≃ₗ[F] (i : Fin s) → B_U i) (eW : W ≃ₗ[F] (i : Fin s) → B_W i)
    (f : modTensorPow F U 0 →ₗ[F] modTensorPow F W 0) (I J : Fin 1 → Fin s) :
    blockProj ((tensorPowBlockEquiv eU 0).arrowCongr
        (tensorPowBlockEquiv eW 0) f) I J =
      ((wordTensorZeroEquiv F B_W I).symm.toLinearMap).comp
        ((blockProj (eU.arrowCongr eW f) (I 0) (J 0)).comp
          (wordTensorZeroEquiv F B_U J).toLinearMap) := by
  ext x
  rw [blockProj_apply, LinearEquiv.arrowCongr_apply, tensorPowBlockEquiv_zero_single]
  rfl

private theorem blockProj_flag_diag {F U W : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] {s : ℕ}
    {domFlag : Fin (s + 1) → Submodule F U} {codFlag : Fin (s + 1) → Submodule F W}
    (eU : U ≃ₗ[F] (i : Fin s) → blockQuot domFlag i)
    (heU_mem : ∀ (j : Fin (s + 1)) (u : U),
      u ∈ domFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eU u i = 0)
    (heU_mk : ∀ (i : Fin s) (x : domFlag i.succ), eU x.1 i = Submodule.Quotient.mk x)
    (eW : W ≃ₗ[F] (i : Fin s) → blockQuot codFlag i)
    (heW_mem : ∀ (j : Fin (s + 1)) (w : W),
      w ∈ codFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eW w i = 0)
    (heW_mk : ∀ (i : Fin s) (y : codFlag i.succ), eW y.1 i = Submodule.Quotient.mk y)
    {S : Submodule F (U →ₗ[F] W)} (hcod : ∀ j, codFlag j = matSpaceImage S (domFlag j))
    (f : S) (i : Fin s) :
    blockProj (eU.arrowCongr eW f.1) i i = blockMapHom S domFlag codFlag hcod i f := by
  apply LinearMap.ext
  intro qx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
  rw [blockProj_apply, LinearEquiv.arrowCongr_apply]
  exact flagSplit_diag eU heU_mem heU_mk eW heW_mem heW_mk hcod f i x

private theorem blockProj_tensorMap {F : Type u'} {U : Type v₁} {W : Type v₂} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    {s : ℕ} {B_U : Fin s → Type v₁} {B_W : Fin s → Type v₂}
    [∀ i, AddCommGroup (B_U i)] [∀ i, Module F (B_U i)]
    [∀ i, AddCommGroup (B_W i)] [∀ i, Module F (B_W i)]
    (eU : U ≃ₗ[F] (i : Fin s) → B_U i) (eW : W ≃ₗ[F] (i : Fin s) → B_W i)
    (q : ℕ) (f₀ : modTensorPow F U q →ₗ[F] modTensorPow F W q) (g : U →ₗ[F] W)
    (I J : Fin (q + 2) → Fin s) :
    blockProj ((tensorPowBlockEquiv eU (q + 1)).arrowCongr
        (tensorPowBlockEquiv eW (q + 1))
        (TensorProduct.map f₀ g :
          modTensorPow F U q ⊗[F] U →ₗ[F] modTensorPow F W q ⊗[F] W)) I J =
      ((wordTensorSuccEquiv F B_W q I).symm.toLinearMap).comp
        ((TensorProduct.map
          (blockProj ((tensorPowBlockEquiv eU q).arrowCongr
            (tensorPowBlockEquiv eW q) f₀) (Fin.init I) (Fin.init J))
          (blockProj (eU.arrowCongr eW g) (I (Fin.last (q + 1))) (J (Fin.last (q + 1))))).comp
          (wordTensorSuccEquiv F B_U q J).toLinearMap) := by
  ext x
  obtain ⟨z, rfl⟩ := (wordTensorSuccEquiv F B_U q J).symm.surjective x
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
      apply (wordTensorSuccEquiv F B_W q I).injective
      have hstep : wordTensorSuccEquiv F B_W q I
          ((((tensorPowBlockEquiv eU (q + 1)).arrowCongr (tensorPowBlockEquiv eW (q + 1)))
            (TensorProduct.map f₀ g :
              modTensorPow F U q ⊗[F] U →ₗ[F] modTensorPow F W q ⊗[F] W))
            (Pi.single J ((wordTensorSuccEquiv F B_U q J).symm (u ⊗ₜ[F] v))) I) =
          wordTensorSuccEquiv F B_W q I ((tensorPowBlockEquiv eW (q + 1))
            ((TensorProduct.map f₀ g :
              modTensorPow F U q ⊗[F] U →ₗ[F] modTensorPow F W q ⊗[F] W)
              ((tensorPowBlockEquiv eU (q + 1)).symm
                (Pi.single J ((wordTensorSuccEquiv F B_U q J).symm (u ⊗ₜ[F] v))))) I) := rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, blockProj_apply, hstep,
        tensorPowBlockEquiv_succ_symm_single]
      have htmul : (TensorProduct.map f₀ g)
          (((tensorPowBlockEquiv eU q).symm (Pi.single (Fin.init J) u)) ⊗ₜ[F]
            (eU.symm (Pi.single (J (Fin.last (q + 1))) v))) =
          (f₀ ((tensorPowBlockEquiv eU q).symm (Pi.single (Fin.init J) u))) ⊗ₜ[F]
            (g (eU.symm (Pi.single (J (Fin.last (q + 1))) v))) := rfl
      rw [htmul, tensorPowBlockEquiv_succ_tmul]
      rfl
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add] at hz₁ hz₂ ⊢
      rw [hz₁, hz₂]

private theorem matSpaceTensorPow_succ_induction {F : Type u'} {U : Type v₁} {W : Type v₂}
    [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    {S : Submodule F (U →ₗ[F] W)} {q : ℕ}
    {P : (modTensorPow F U (q + 1) →ₗ[F] modTensorPow F W (q + 1)) → Prop}
    (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : F) a, P a → P (c • a))
    (htmul : ∀ f₀ ∈ matSpaceTensorPow S q, ∀ g ∈ S,
      P (TensorProduct.map f₀ g :
        modTensorPow F U q ⊗[F] U →ₗ[F] modTensorPow F W q ⊗[F] W))
    {f : modTensorPow F U (q + 1) →ₗ[F] modTensorPow F W (q + 1)}
    (hf : f ∈ matSpaceTensorPow S (q + 1)) :
    P f := by
  rw [matSpaceTensorPow_succ] at hf
  exact tensorMatSpace_induction (U := modTensorPow F U q) (U' := U)
    (W := modTensorPow F W q) (W' := W) h0 hadd hsmul htmul hf

private theorem blockProj_matSpaceTensorPow_eq_zero {F : Type u'} {U : Type v₁} {W : Type v₂}
    [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    {s : ℕ} {domFlag : Fin (s + 1) → Submodule F U} {codFlag : Fin (s + 1) → Submodule F W}
    (eU : U ≃ₗ[F] (i : Fin s) → blockQuot domFlag i)
    (heU_mem : ∀ (j : Fin (s + 1)) (u : U),
      u ∈ domFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eU u i = 0)
    (eW : W ≃ₗ[F] (i : Fin s) → blockQuot codFlag i)
    (heW_mem : ∀ (j : Fin (s + 1)) (w : W),
      w ∈ codFlag j ↔ ∀ i : Fin s, j.val ≤ i.val → eW w i = 0)
    {S : Submodule F (U →ₗ[F] W)}
    (htri : ∀ f ∈ S, ∀ j : Fin (s + 1), (domFlag j).map f ≤ codFlag j) :
    ∀ (q : ℕ) {f : modTensorPow F U q →ₗ[F] modTensorPow F W q},
      f ∈ matSpaceTensorPow S q →
      ∀ (I J : Fin (q + 1) → Fin s), ¬ (∀ ν : Fin (q + 1), I ν ≤ J ν) →
      blockProj ((tensorPowBlockEquiv eU q).arrowCongr (tensorPowBlockEquiv eW q) f) I J = 0
  | 0, f, hf, I, J, hnot => by
      rw [matSpaceTensorPow_zero] at hf
      have hij : J 0 < I 0 := lt_of_not_ge fun hle ↦ hnot fun ν ↦ by fin_cases ν; exact hle
      ext x
      simp only [blockProj_apply, LinearEquiv.arrowCongr_apply,
        tensorPowBlockEquiv_zero_single, LinearMap.zero_apply]
      apply (wordTensorZeroEquiv F (blockQuot codFlag) I).injective
      rw [map_zero]
      change eW (f (eU.symm (Pi.single (J 0) _))) (I 0) = 0
      exact flagSplit_tri eU heU_mem eW heW_mem (htri f hf) hij _
  | q + 1, f, hf, I, J, hnot => by
      refine matSpaceTensorPow_succ_induction
        (P := fun g ↦ blockProj ((tensorPowBlockEquiv eU (q + 1)).arrowCongr
          (tensorPowBlockEquiv eW (q + 1)) g) I J = 0)
        (by ext x; rw [blockProj_apply, map_zero, LinearMap.zero_apply, Pi.zero_apply]; rfl)
        (fun a b ha hb ↦ by
          ext x
          have ha' := LinearMap.congr_fun ha x
          have hb' := LinearMap.congr_fun hb x
          rw [blockProj_apply, LinearMap.zero_apply] at ha' hb'
          rw [blockProj_apply, LinearMap.zero_apply]
          change ((tensorPowBlockEquiv eU (q + 1)).arrowCongr (tensorPowBlockEquiv eW (q + 1))
            (a + b)) (Pi.single J x) I = 0
          rw [LinearEquiv.map_add, LinearMap.add_apply, Pi.add_apply, ha', hb', add_zero])
        (fun c a ha ↦ by
          ext x
          have ha' := LinearMap.congr_fun ha x
          rw [blockProj_apply, LinearMap.zero_apply] at ha'
          rw [blockProj_apply, LinearMap.zero_apply]
          change ((tensorPowBlockEquiv eU (q + 1)).arrowCongr (tensorPowBlockEquiv eW (q + 1))
            (c • a)) (Pi.single J x) I = 0
          rw [LinearEquiv.map_smul, LinearMap.smul_apply, Pi.smul_apply, ha', smul_zero])
        (fun f₀ hf₀ g hg ↦ by
          rw [blockProj_tensorMap]
          by_cases hinit : ∀ ν : Fin (q + 1), Fin.init I ν ≤ Fin.init J ν
          · have hlast : ¬ (I (Fin.last (q + 1)) ≤ J (Fin.last (q + 1))) := fun hle ↦
              hnot fun ν ↦ Fin.lastCases hle hinit ν
            have h0 : blockProj (eU.arrowCongr eW g)
                (I (Fin.last (q + 1))) (J (Fin.last (q + 1))) = 0 := by
              apply LinearMap.ext
              intro qx
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
              rw [blockProj_apply, LinearEquiv.arrowCongr_apply, LinearMap.zero_apply]
              exact flagSplit_tri eU heU_mem eW heW_mem (htri g hg) (lt_of_not_ge hlast)
                (Submodule.Quotient.mk x)
            rw [h0, TensorProduct.map_zero_right, LinearMap.zero_comp, LinearMap.comp_zero]
          · have h0 := blockProj_matSpaceTensorPow_eq_zero eU heU_mem eW heW_mem htri q hf₀
              (Fin.init I) (Fin.init J) hinit
            rw [h0, TensorProduct.map_zero_left, LinearMap.zero_comp, LinearMap.comp_zero]) hf

end BlockDecomposition

/-! ### Row-Column Cover Upper Bound (`prop:cover`) -/

section CoverUpperBound

/-- **Row-column cover upper bound (`prop:cover`)**: for any field $F$, any block upper
triangular matrix space $S \subseteq \mathrm{Hom}_F(U, W)$ with positive block dimensions
$a_i, b_i$ and nondecreasing slopes $a_i / b_i$, and every $q \in \mathbb{N}$,
$\mathrm{mrk}(S^{\otimes (q+1)}) \le \left(\sum_i \sqrt{a_i b_i}\right)^{q+1}$. -/
theorem maxRank_matSpaceTensorPow_le_of_blockUpperTriangular
    {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} {s : ℕ}
    (domFlag : Fin (s + 1) → Submodule F U)
    (codFlag : Fin (s + 1) → Submodule F W)
    (hdom_mono : StrictMono domFlag) (hdom0 : domFlag 0 = ⊥) (hdom_last : domFlag (Fin.last s) = ⊤)
    (hcod_mono : StrictMono codFlag) (hcod0 : codFlag 0 = ⊥) (hcod_last : codFlag (Fin.last s) = ⊤)
    (htri : ∀ f ∈ S, ∀ j : Fin (s + 1), (domFlag j).map f ≤ codFlag j)
    (hslopes : ∀ i j : Fin s, i ≤ j →
      (Module.finrank F (blockQuot codFlag i) : ℝ) /
          (Module.finrank F (blockQuot domFlag i) : ℝ) ≤
        (Module.finrank F (blockQuot codFlag j) : ℝ) /
          (Module.finrank F (blockQuot domFlag j) : ℝ))
    (q : ℕ) :
    (maxRank (matSpaceTensorPow S q) : ℝ) ≤
      (∑ i : Fin s, Real.sqrt ((Module.finrank F (blockQuot codFlag i) : ℝ) *
        (Module.finrank F (blockQuot domFlag i) : ℝ))) ^ (q + 1) := by
  classical
  obtain ⟨eU, heU_mem, _⟩ := flagSplitEquivAux s domFlag hdom_mono.monotone hdom0 hdom_last
  obtain ⟨eW, heW_mem, _⟩ := flagSplitEquivAux s codFlag hcod_mono.monotone hcod0 hcod_last
  let a : Fin s → ℕ := fun i ↦ Module.finrank F (blockQuot codFlag i)
  let b : Fin s → ℕ := fun i ↦ Module.finrank F (blockQuot domFlag i)
  have ha_pos : ∀ i : Fin s, 0 < a i := fun i ↦ by
    have hlt := Submodule.finrank_lt_finrank_of_lt (hcod_mono i.castSucc_lt_succ)
    have hq := finrank_blockQuot codFlag hcod_mono.monotone i
    change a i + _ = _ at hq
    omega
  have hb_pos : ∀ i : Fin s, 0 < b i := fun i ↦ by
    have hlt := Submodule.finrank_lt_finrank_of_lt (hdom_mono i.castSucc_lt_succ)
    have hq := finrank_blockQuot domFlag hdom_mono.monotone i
    change b i + _ = _ at hq
    omega
  obtain ⟨f, hfS, hmax⟩ := exists_mem_finrank_eq_maxRank (matSpaceTensorPow S q)
  rw [← hmax]
  let eU_pow := tensorPowBlockEquiv eU q
  let eW_pow := tensorPowBlockEquiv eW q
  let f' := (eU_pow.arrowCongr eW_pow) f
  have hrank_eq : Module.finrank F (LinearMap.range f) = Module.finrank F (LinearMap.range f') := by
    have hrange : LinearMap.range f' = (LinearMap.range f).map eW_pow.toLinearMap := by
      ext w
      simp only [LinearMap.mem_range, LinearEquiv.arrowCongr_apply, Submodule.mem_map,
        LinearEquiv.coe_coe, f']
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨f (eU_pow.symm u), ⟨eU_pow.symm u, rfl⟩, hu⟩,
        fun ⟨_, ⟨u, rfl⟩, hw⟩ ↦ ⟨eU_pow u, by simpa using hw⟩⟩
    rw [hrange, (eW_pow.submoduleMap _).finrank_eq]
  rw [hrank_eq]
  let w : Fin s → ℝ := fun i ↦ Real.sqrt ((a i : ℝ) / (b i : ℝ))
  let wWord : (Fin (q + 1) → Fin s) → ℝ := fun I ↦ ∏ ν : Fin (q + 1), w (I ν)
  let RowSet : Finset (Fin (q + 1) → Fin s) := Finset.univ.filter (fun I ↦ wWord I ≤ 1)
  let ColSet : Finset (Fin (q + 1) → Fin s) := Finset.univ.filter (fun J ↦ 1 < wWord J)
  let UDom := (I : Fin (q + 1) → Fin s) → wordTensor F (blockQuot domFlag) q I
  let WCod := (I : Fin (q + 1) → Fin s) → wordTensor F (blockQuot codFlag) q I
  let K : Submodule F UDom :=
    { carrier := { u | ∀ J ∈ ColSet, u J = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy J hJ ↦ by rw [Pi.add_apply, hx J hJ, hy J hJ, add_zero]
      smul_mem' := fun c _ hx J hJ ↦ by rw [Pi.smul_apply, hx J hJ, smul_zero] }
  let WRow : Submodule F WCod :=
    { carrier := { v | ∀ I ∈ ColSet, v I = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy I hI ↦ by rw [Pi.add_apply, hx I hI, hy I hI, add_zero]
      smul_mem' := fun c _ hx I hI ↦ by rw [Pi.smul_apply, hx I hI, smul_zero] }
  have hK_map : K.map f' ≤ WRow := by
    rintro _ ⟨u, hu, rfl⟩ I hI
    rw [blockProj_sum_apply]
    apply Finset.sum_eq_zero
    intro J _
    by_cases hJ : J ∈ ColSet
    · rw [hu J hJ, map_zero]
    · have hJw : wWord J ≤ 1 := by
        simp only [ColSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hJ
        exact hJ
      have hIw : 1 < wWord I := (Finset.mem_filter.mp hI).2
      have hnot : ¬ (∀ ν : Fin (q + 1), I ν ≤ J ν) := fun hle ↦ by
        have hwle : wWord I ≤ wWord J :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
            fun ν _ ↦ Real.sqrt_le_sqrt (hslopes (I ν) (J ν) (hle ν))
        linarith
      have hbp := blockProj_matSpaceTensorPow_eq_zero eU heU_mem eW heW_mem htri q hfS I J hnot
      change (blockProj f' I J) (u J) = 0
      rw [hbp, LinearMap.zero_apply]
  let πCol : UDom →ₗ[F] (∀ J : ColSet, wordTensor F (blockQuot domFlag) q J.1) :=
    { toFun := fun u J ↦ u J.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπCol_ker : LinearMap.ker πCol = K := by
    ext u
    simp [πCol, K, funext_iff]
  have hπCol_surj : Function.Surjective πCol := fun v ↦
    ⟨fun J ↦ if hJ : J ∈ ColSet then v ⟨J, hJ⟩ else 0, by
      ext J
      simp [πCol, J.2]⟩
  have hfin_quot : Module.finrank F (UDom ⧸ K) =
      ∑ J ∈ ColSet, Module.finrank F (wordTensor F (blockQuot domFlag) q J) := by
    have heq : (UDom ⧸ K) ≃ₗ[F] (∀ J : ColSet, wordTensor F (blockQuot domFlag) q J.1) :=
      (Submodule.quotEquivOfEq _ _ hπCol_ker.symm).trans
        ((LinearMap.quotKerEquivRange πCol).trans
          (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hπCol_surj)))
    rw [heq.finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_coe_sort ColSet (fun J ↦ Module.finrank F (wordTensor F (blockQuot domFlag) q J))]
  let πRow : WRow →ₗ[F] (∀ I : RowSet, wordTensor F (blockQuot codFlag) q I.1) :=
    { toFun := fun v I ↦ v.1 I.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπRow_inj : Function.Injective πRow := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    ext I
    by_cases hI : I ∈ ColSet
    · exact v.2 I hI
    · have hIR : I ∈ RowSet := by
        simp only [ColSet, RowSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hI ⊢
        exact hI
      exact congrFun (LinearMap.mem_ker.mp hv) ⟨I, hIR⟩
  have hfin_WRow : Module.finrank F WRow ≤
      ∑ I ∈ RowSet, Module.finrank F (wordTensor F (blockQuot codFlag) q I) := by
    calc Module.finrank F WRow
        ≤ Module.finrank F (∀ I : RowSet, wordTensor F (blockQuot codFlag) q I.1) :=
            LinearMap.finrank_le_finrank_of_injective hπRow_inj
      _ = ∑ I ∈ RowSet, Module.finrank F (wordTensor F (blockQuot codFlag) q I) := by
            rw [Module.finrank_pi_fintype,
              Finset.sum_coe_sort RowSet
                (fun I ↦ Module.finrank F (wordTensor F (blockQuot codFlag) q I))]
  have hker_le : Module.finrank F (LinearMap.ker (f'.domRestrict K)) ≤
      Module.finrank F (LinearMap.ker f') := by
    let ιker : LinearMap.ker (f'.domRestrict K) →ₗ[F] LinearMap.ker f' :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hιker_inj : Function.Injective ιker := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f' ↦ z.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hιker_inj
  have hrank_K : Module.finrank F (LinearMap.range (f'.domRestrict K)) =
      Module.finrank F (K.map f') := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ ?_)
    ext w
    simp [Submodule.mem_map]
  have hrk_full : Module.finrank F (LinearMap.range f') + Module.finrank F (LinearMap.ker f') =
      Module.finrank F UDom :=
    LinearMap.finrank_range_add_finrank_ker f'
  have hrk_K : Module.finrank F (K.map f') +
      Module.finrank F (LinearMap.ker (f'.domRestrict K)) = Module.finrank F K := by
    simpa only [hrank_K] using LinearMap.finrank_range_add_finrank_ker (f'.domRestrict K)
  have hkq : (∑ J ∈ ColSet, Module.finrank F (wordTensor F (blockQuot domFlag) q J)) +
      Module.finrank F K = Module.finrank F UDom := by
    simpa only [hfin_quot] using Submodule.finrank_quotient_add_finrank K
  have hrank_le_nat : Module.finrank F (LinearMap.range f') ≤
      ∑ I ∈ RowSet, Module.finrank F (wordTensor F (blockQuot codFlag) q I) +
        ∑ J ∈ ColSet, Module.finrank F (wordTensor F (blockQuot domFlag) q J) := by
    have hmap_le := (Submodule.finrank_mono hK_map).trans hfin_WRow
    omega
  let A_word : (Fin (q + 1) → Fin s) → ℕ := fun I ↦ ∏ ν, a (I ν)
  let B_word : (Fin (q + 1) → Fin s) → ℕ := fun I ↦ ∏ ν, b (I ν)
  have hA_eq : ∀ I, Module.finrank F (wordTensor F (blockQuot codFlag) q I) = A_word I :=
    fun I ↦ finrank_wordTensor F (blockQuot codFlag) q I
  have hB_eq : ∀ I, Module.finrank F (wordTensor F (blockQuot domFlag) q I) = B_word I :=
    fun I ↦ finrank_wordTensor F (blockQuot domFlag) q I
  have hw_sq : ∀ I, wWord I ^ 2 = (A_word I : ℝ) / (B_word I : ℝ) := fun I ↦ by
    dsimp [wWord, w, A_word, B_word]
    rw [← Finset.prod_pow]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    exact Real.sq_sqrt (by positivity)
  have hRow_le : ∀ I ∈ RowSet,
      (A_word I : ℝ) ≤ Real.sqrt ((A_word I : ℝ) * (B_word I : ℝ)) := fun I hI ↦ by
    have hIw : wWord I ≤ 1 := (Finset.mem_filter.mp hI).2
    have hw0 : 0 ≤ wWord I := Finset.prod_nonneg fun ν _ ↦ Real.sqrt_nonneg _
    have hsq : wWord I ^ 2 ≤ 1 := by nlinarith
    rw [hw_sq I, div_le_one (Nat.cast_pos.mpr (Finset.prod_pos fun ν _ ↦ hb_pos (I ν)))] at hsq
    calc (A_word I : ℝ) = Real.sqrt ((A_word I : ℝ) * (A_word I : ℝ)) :=
            (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt ((A_word I : ℝ) * (B_word I : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  have hCol_le : ∀ J ∈ ColSet,
      (B_word J : ℝ) ≤ Real.sqrt ((A_word J : ℝ) * (B_word J : ℝ)) := fun J hJ ↦ by
    have hJw : 1 < wWord J := (Finset.mem_filter.mp hJ).2
    have hsq : 1 ≤ wWord J ^ 2 := by nlinarith
    rw [hw_sq J, one_le_div (Nat.cast_pos.mpr (Finset.prod_pos fun ν _ ↦ hb_pos (J ν)))] at hsq
    change (B_word J : ℝ) ≤ (A_word J : ℝ) at hsq
    calc (B_word J : ℝ) = Real.sqrt ((B_word J : ℝ) * (B_word J : ℝ)) :=
            (Real.sqrt_mul_self (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt ((A_word J : ℝ) * (B_word J : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
  have hpart : RowSet ∪ ColSet = Finset.univ ∧ Disjoint RowSet ColSet := by
    refine ⟨?_, ?_⟩
    · ext I
      simp only [RowSet, ColSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt (wWord I) 1⟩
    · rw [Finset.disjoint_left]
      intro I hIR hIC
      have h1 := (Finset.mem_filter.mp hIR).2
      have h2 := (Finset.mem_filter.mp hIC).2
      linarith
  have hrank_le_nat' : Module.finrank F (LinearMap.range f') ≤
      ∑ I ∈ RowSet, A_word I + ∑ J ∈ ColSet, B_word J := by
    simpa only [hA_eq, hB_eq] using hrank_le_nat
  calc (Module.finrank F (LinearMap.range f') : ℝ)
      ≤ ∑ I ∈ RowSet, (A_word I : ℝ) + ∑ J ∈ ColSet, (B_word J : ℝ) := by
          exact_mod_cast hrank_le_nat'
    _ ≤ ∑ I ∈ RowSet, Real.sqrt ((A_word I : ℝ) * (B_word I : ℝ)) +
          ∑ J ∈ ColSet, Real.sqrt ((A_word J : ℝ) * (B_word J : ℝ)) :=
          add_le_add (Finset.sum_le_sum hRow_le) (Finset.sum_le_sum hCol_le)
    _ = ∑ I : Fin (q + 1) → Fin s, Real.sqrt ((A_word I : ℝ) * (B_word I : ℝ)) := by
          rw [← Finset.sum_union hpart.2, hpart.1]
    _ = ∑ I : Fin (q + 1) → Fin s,
          ∏ ν : Fin (q + 1), Real.sqrt ((a (I ν) : ℝ) * (b (I ν) : ℝ)) := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          dsimp [A_word, B_word]
          push_cast
          rw [← Finset.prod_mul_distrib]
          exact Real.sqrt_prod Finset.univ
            (x := fun ν ↦ (a (I ν) : ℝ) * (b (I ν) : ℝ)) (fun ν _ ↦ by positivity)
    _ = (∑ i : Fin s, Real.sqrt ((a i : ℝ) * (b i : ℝ))) ^ (q + 1) := by
          rw [Finset.sum_pow']
          simp [Fintype.piFinset_univ]

/-- Corollary of `prop:cover` for any `SlopeFiltration S`. -/
theorem SlopeFiltration.maxRank_matSpaceTensorPow_le {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) (q : ℕ) :
    (maxRank (matSpaceTensorPow S q) : ℝ) ≤
      (∑ i : Fin Fl.len, Real.sqrt ((Fl.blockCodDim i : ℝ) * (Fl.blockDomDim i : ℝ))) ^
        (q + 1) :=
  maxRank_matSpaceTensorPow_le_of_blockUpperTriangular Fl.domFlag Fl.codFlag
    Fl.domFlag_strictMono Fl.domFlag_zero Fl.domFlag_last
    Fl.codFlag_strictMono Fl.codFlag_zero Fl.codFlag_last
    (fun f hf j ↦ by
      rw [Fl.codFlag_eq j, matSpaceImage_def]
      exact le_iSup₂ (f := fun s _ ↦ (Fl.domFlag j).map s) f hf)
    (fun i j hij ↦ Fl.slopes_strictMono.monotone hij) q

end CoverUpperBound

/-! ### Word-Set Lower Bound -/

section WordSetLowerBound

private def wordDiagSpace {F U W : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) :
    (q : ℕ) → (I : Fin (q + 1) → Fin Fl.len) →
      Submodule F (wordTensor F (blockQuot Fl.domFlag) q I →ₗ[F]
        wordTensor F (blockQuot Fl.codFlag) q I)
  | 0, I =>
      (Fl.diagBlockOf (I 0)).map
        ((wordTensorZeroEquiv F (blockQuot Fl.domFlag) I).symm.arrowCongr
          (wordTensorZeroEquiv F (blockQuot Fl.codFlag) I).symm).toLinearMap
  | q + 1, I =>
      (tensorMatSpace (wordDiagSpace Fl q (Fin.init I))
          (Fl.diagBlockOf (I (Fin.last (q + 1))))).map
        ((wordTensorSuccEquiv F (blockQuot Fl.domFlag) q I).symm.arrowCongr
          (wordTensorSuccEquiv F (blockQuot Fl.codFlag) q I).symm).toLinearMap

private theorem wordDiagSpace_isRatioBalanced {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) :
    ∀ (q : ℕ) (I : Fin (q + 1) → Fin Fl.len), IsRatioBalanced (wordDiagSpace Fl q I)
  | 0, I => by
      dsimp [wordDiagSpace]
      refine isRatioBalanced_congr _ _ ?_
      rw [Fl.diagBlockOf_def]
      exact Fl.diagBlock_balanced (I 0)
  | q + 1, I => by
      dsimp [wordDiagSpace]
      refine isRatioBalanced_congr _ _ ?_
      have ih := wordDiagSpace_isRatioBalanced Fl q (Fin.init I)
      have hlast : IsRatioBalanced (Fl.diagBlockOf (I (Fin.last (q + 1)))) := by
        rw [Fl.diagBlockOf_def]
        exact Fl.diagBlock_balanced _
      exact ih.tensorMatSpace hlast

private theorem mem_wordDiagSpace_exists_matSpaceTensorPow {F U W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S)
    (eU : U ≃ₗ[F] (i : Fin Fl.len) → blockQuot Fl.domFlag i)
    (heU_mem : ∀ (j : Fin (Fl.len + 1)) (u : U),
      u ∈ Fl.domFlag j ↔ ∀ i : Fin Fl.len, j.val ≤ i.val → eU u i = 0)
    (heU_mk : ∀ (i : Fin Fl.len) (x : Fl.domFlag i.succ), eU x.1 i = Submodule.Quotient.mk x)
    (eW : W ≃ₗ[F] (i : Fin Fl.len) → blockQuot Fl.codFlag i)
    (heW_mem : ∀ (j : Fin (Fl.len + 1)) (w : W),
      w ∈ Fl.codFlag j ↔ ∀ i : Fin Fl.len, j.val ≤ i.val → eW w i = 0)
    (heW_mk : ∀ (i : Fin Fl.len) (y : Fl.codFlag i.succ), eW y.1 i = Submodule.Quotient.mk y) :
    ∀ (q : ℕ) (I : Fin (q + 1) → Fin Fl.len)
      {M : wordTensor F (blockQuot Fl.domFlag) q I →ₗ[F]
        wordTensor F (blockQuot Fl.codFlag) q I},
      M ∈ wordDiagSpace Fl q I →
      ∃ f ∈ matSpaceTensorPow S q,
        blockProj ((tensorPowBlockEquiv eU q).arrowCongr
          (tensorPowBlockEquiv eW q) f) I I = M
  | 0, I, M, hM => by
      dsimp [wordDiagSpace] at hM
      rcases Submodule.mem_map.mp hM with ⟨M0, hM0, rfl⟩
      rw [Fl.diagBlockOf_def, mem_diagBlock_iff] at hM0
      obtain ⟨f, rfl⟩ := hM0
      let f0 : modTensorPow F U 0 →ₗ[F] modTensorPow F W 0 := f.1
      have hf0_mem : f0 ∈ matSpaceTensorPow S 0 := (matSpaceTensorPow_zero S).symm ▸ f.2
      refine ⟨f0, hf0_mem, ?_⟩
      rw [blockProj_tensorPow_zero, blockProj_flag_diag eU heU_mem heU_mk eW heW_mem heW_mk
        Fl.codFlag_eq f (I 0)]
      rfl
  | q + 1, I, M, hM => by
      dsimp [wordDiagSpace] at hM
      rcases Submodule.mem_map.mp hM with ⟨M', hM', rfl⟩
      have hpre : ∀ G ∈ tensorMatSpace (wordDiagSpace Fl q (Fin.init I))
          (Fl.diagBlockOf (I (Fin.last (q + 1)))),
          ∃ f ∈ matSpaceTensorPow S (q + 1),
            blockProj ((tensorPowBlockEquiv eU (q + 1)).arrowCongr
              (tensorPowBlockEquiv eW (q + 1)) f) I I =
              ((wordTensorSuccEquiv F (blockQuot Fl.domFlag) q I).symm.arrowCongr
                (wordTensorSuccEquiv F (blockQuot Fl.codFlag) q I).symm) G := by
        intro G hG
        refine tensorMatSpace_induction
          (P := fun H ↦ ∃ f ∈ matSpaceTensorPow S (q + 1),
            blockProj ((tensorPowBlockEquiv eU (q + 1)).arrowCongr
              (tensorPowBlockEquiv eW (q + 1)) f) I I =
              ((wordTensorSuccEquiv F (blockQuot Fl.domFlag) q I).symm.arrowCongr
                (wordTensorSuccEquiv F (blockQuot Fl.codFlag) q I).symm) H)
          ⟨0, Submodule.zero_mem _, by simp⟩
          (fun a b ⟨fa, hfa, haeq⟩ ⟨fb, hfb, hbeq⟩ ↦
            ⟨fa + fb, Submodule.add_mem _ hfa hfb, by
              rw [map_add, LinearEquiv.map_add, blockProj_add, haeq, hbeq]⟩)
          (fun c a ⟨fa, hfa, haeq⟩ ↦
            ⟨c • fa, Submodule.smul_mem _ c hfa, by
              rw [map_smul, LinearEquiv.map_smul, blockProj_smul, haeq]⟩)
          (fun M0 hM0 M1 hM1 ↦ by
            obtain ⟨f0, hf0, hf0_eq⟩ := mem_wordDiagSpace_exists_matSpaceTensorPow Fl
              eU heU_mem heU_mk eW heW_mem heW_mk q (Fin.init I) hM0
            rw [Fl.diagBlockOf_def, mem_diagBlock_iff] at hM1
            obtain ⟨g, rfl⟩ := hM1
            refine ⟨(TensorProduct.map f0 g.1 :
                modTensorPow F U q ⊗[F] U →ₗ[F] modTensorPow F W q ⊗[F] W), ?_, ?_⟩
            · rw [matSpaceTensorPow_succ]
              exact map_mem_tensorMatSpace hf0 g.2
            · rw [blockProj_tensorMap, hf0_eq,
                blockProj_flag_diag eU heU_mem heU_mk eW heW_mem heW_mk
                  Fl.codFlag_eq g (I (Fin.last (q + 1)))]
              rfl) hG
      exact hpre M' hM'

/-- **Symmetric-word lower bound (`thm:exactspace`, core block-combination step)**: over an
infinite field, if `WSet` is a finite set of words of length `q + 1` on each of which the
codomain and domain tensor block dimensions match, then
`∑ I ∈ WSet, ∏ ν, Fl.blockDomDim (I ν) ≤ 2 * maxRank (matSpaceTensorPow S q)`. -/
theorem SlopeFiltration.maxRank_matSpaceTensorPow_ge_of_wordSet {F U W : Type*}
    [Field F] [Infinite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) (q : ℕ)
    (WSet : Finset (Fin (q + 1) → Fin Fl.len))
    (hdim : ∀ I ∈ WSet,
      (∏ ν : Fin (q + 1), Fl.blockCodDim (I ν)) = ∏ ν : Fin (q + 1), Fl.blockDomDim (I ν)) :
    (∑ I ∈ WSet, ∏ ν : Fin (q + 1), Fl.blockDomDim (I ν)) ≤
      2 * maxRank (matSpaceTensorPow S q) := by
  classical
  let eUSigma := flagSplitEquivAux Fl.len Fl.domFlag
    Fl.domFlag_strictMono.monotone Fl.domFlag_zero Fl.domFlag_last
  let eWSigma := flagSplitEquivAux Fl.len Fl.codFlag
    Fl.codFlag_strictMono.monotone Fl.codFlag_zero Fl.codFlag_last
  let eU := eUSigma.1
  let heU_mem := eUSigma.2.1
  let heU_mk := eUSigma.2.2
  let eW := eWSigma.1
  let heW_mem := eWSigma.2.1
  let heW_mk := eWSigma.2.2
  let htri : ∀ f ∈ S, ∀ j : Fin (Fl.len + 1), (Fl.domFlag j).map f ≤ Fl.codFlag j := by
    intro f hf j
    rw [Fl.codFlag_eq j, matSpaceImage_def]
    exact le_iSup₂ (f := fun s _ ↦ (Fl.domFlag j).map s) f hf
  have hw_data : ∀ I : WSet,
      ∃ (M : wordTensor F (blockQuot Fl.domFlag) q I.1 →ₗ[F]
          wordTensor F (blockQuot Fl.codFlag) q I.1)
        (f : modTensorPow F U q →ₗ[F] modTensorPow F W q),
        M ∈ wordDiagSpace Fl q I.1 ∧
        f ∈ matSpaceTensorPow S q ∧
        blockProj ((tensorPowBlockEquiv eU q).arrowCongr
          (tensorPowBlockEquiv eW q) f) I.1 I.1 = M ∧
        Module.finrank F (wordTensor F (blockQuot Fl.domFlag) q I.1) ≤
          2 * Module.finrank F (LinearMap.range M) := by
    intro I
    have hbal := wordDiagSpace_isRatioBalanced Fl q I.1
    have hdim_I : Module.finrank F (wordTensor F (blockQuot Fl.domFlag) q I.1) =
        Module.finrank F (wordTensor F (blockQuot Fl.codFlag) q I.1) := by
      rw [finrank_wordTensor, finrank_wordTensor]
      exact (hdim I.1 I.2).symm
    have hhalf := hbal.finrank_le_two_mul_maxRank hdim_I
    obtain ⟨M, hM, hmax⟩ := exists_mem_finrank_eq_maxRank (wordDiagSpace Fl q I.1)
    obtain ⟨f, hf, hfeq⟩ := mem_wordDiagSpace_exists_matSpaceTensorPow Fl
      eU heU_mem heU_mk eW heW_mem heW_mk q I.1 hM
    exact ⟨M, f, hM, hf, hfeq, hmax ▸ hhalf⟩
  choose M_w f_w hM_w hf_w hf_proj hr_le using hw_data
  let r : WSet → ℕ := fun I ↦ Module.finrank F (LinearMap.range (M_w I))
  have hpre_data : ∀ I : WSet, ∃ (u : Fin (r I) → wordTensor F (blockQuot Fl.domFlag) q I.1)
      (ℓ : Fin (r I) → wordTensor F (blockQuot Fl.codFlag) q I.1 →ₗ[F] F),
      ∀ a b : Fin (r I), ℓ a (M_w I (u b)) = if a = b then 1 else 0 := by
    intro I
    let bI : Module.Basis (Fin (r I)) F (LinearMap.range (M_w I)) :=
      Module.finBasis F (LinearMap.range (M_w I))
    have hpre : ∀ k : Fin (r I), ∃ u : wordTensor F (blockQuot Fl.domFlag) q I.1,
        M_w I u = (bI k : wordTensor F (blockQuot Fl.codFlag) q I.1) := fun k ↦ (bI k).2
    choose u hu using hpre
    obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range (M_w I))
    let proj := Submodule.projectionOnto (LinearMap.range (M_w I)) C hcompl
    let ℓ : Fin (r I) → wordTensor F (blockQuot Fl.codFlag) q I.1 →ₗ[F] F :=
      fun a ↦ (bI.coord a).comp proj
    refine ⟨u, ℓ, fun a b ↦ ?_⟩
    have hmem : M_w I (u b) ∈ LinearMap.range (M_w I) := ⟨u b, rfl⟩
    have hproj : proj (M_w I (u b)) = ⟨M_w I (u b), hmem⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hcompl hmem
    change bI.coord a (proj (M_w I (u b))) = _
    rw [hproj]
    have hsub : (⟨M_w I (u b), hmem⟩ : LinearMap.range (M_w I)) = bI b :=
      Subtype.ext (hu b)
    rw [hsub, Module.Basis.coord_apply, bI.repr_self, Finsupp.single_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  choose u_w ℓ_w hℓu using hpre_data
  let A_poly : ∀ I : WSet,
      Matrix (Fin (r I)) (Fin (r I)) (MvPolynomial WSet F) := fun I ↦
    Matrix.of fun a b ↦ ∑ J : WSet,
      MvPolynomial.X J * MvPolynomial.C
        (ℓ_w I a (blockProj ((tensorPowBlockEquiv eU q).arrowCongr
          (tensorPowBlockEquiv eW q) (f_w J)) I.1 I.1 (u_w I b)))
  have hdet_ne : ∀ I : WSet, (A_poly I).det ≠ 0 := by
    intro I hzero
    let eI : WSet → F := Pi.single I 1
    have heval : MvPolynomial.eval eI (A_poly I).det = 0 := by
      rw [hzero, map_zero]
    have hmap : MvPolynomial.eval eI (A_poly I).det =
        ((A_poly I).map (MvPolynomial.eval eI)).det :=
      RingHom.map_det (MvPolynomial.eval eI) (A_poly I)
    have hmat : (A_poly I).map (MvPolynomial.eval eI) = 1 := by
      ext a b
      simp only [Matrix.map_apply, A_poly, Matrix.of_apply, map_sum, map_mul,
        MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.one_apply]
      rw [Finset.sum_eq_single I]
      · simp only [eI, Pi.single_eq_same, one_mul, hf_proj I, hℓu I a b]
      · intro J _ hJI
        simp [eI, Pi.single_eq_of_ne hJI]
      · intro hI
        exact absurd (Finset.mem_univ I) hI
    rw [hmap, hmat, Matrix.det_one] at heval
    exact one_ne_zero heval
  have hprod_ne : (∏ I : WSet, (A_poly I).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun I _ ↦ hdet_ne I
  have hex_t : ∃ t : WSet → F, ∀ I : WSet, MvPolynomial.eval t (A_poly I).det ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero_all : ∀ t : WSet → F,
        MvPolynomial.eval t (∏ I : WSet, (A_poly I).det) = MvPolynomial.eval t 0 := by
      intro t
      rw [map_zero, map_prod]
      obtain ⟨I, hI⟩ := hnone t
      exact Finset.prod_eq_zero (Finset.mem_univ I) hI
    exact hprod_ne (MvPolynomial.funext hzero_all)
  obtain ⟨t, ht⟩ := hex_t
  let f : modTensorPow F U q →ₗ[F] modTensorPow F W q := ∑ J : WSet, t J • f_w J
  have hf_mem : f ∈ matSpaceTensorPow S q :=
    Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ _ (hf_w J)
  let F' := ((tensorPowBlockEquiv eU q).arrowCongr (tensorPowBlockEquiv eW q)) f
  let DomProd := (I : Fin (q + 1) → Fin Fl.len) → wordTensor F (blockQuot Fl.domFlag) q I
  let CodProd := (I : Fin (q + 1) → Fin Fl.len) → wordTensor F (blockQuot Fl.codFlag) q I
  let Coeff := ∀ I : WSet, Fin (r I) → F
  let ι : Coeff →ₗ[F] DomProd :=
    ∑ I : WSet,
      (LinearMap.single F
        (fun K : Fin (q + 1) → Fin Fl.len ↦ wordTensor F (blockQuot Fl.domFlag) q K) I.1).comp
        ((∑ b : Fin (r I), (LinearMap.proj b).smulRight (u_w I b)).comp (LinearMap.proj I))
  have hι_apply : ∀ x, ι x = ∑ I : WSet, Pi.single I.1 (∑ b : Fin (r I), x I b • u_w I b) := by
    intro x
    ext J
    simp only [ι, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply, LinearMap.smulRight_apply, Finset.sum_apply]
    rfl
  let π : CodProd →ₗ[F] Coeff :=
    LinearMap.pi fun I ↦ LinearMap.pi fun a ↦ (ℓ_w I a).comp (LinearMap.proj I.1)
  have hΦ_inj : Function.Injective (π.comp (F'.comp ι)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    let T : Finset WSet := Finset.univ.filter (fun I : WSet ↦ x I ≠ 0)
    have hTne : T.Nonempty := by
      have : ∃ I : WSet, x I ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx0 (funext h0)
      obtain ⟨I, hI⟩ := this
      exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
    obtain ⟨Imax, hImax_T, hImax_max⟩ :=
      Finset.exists_max_image T (fun I : WSet ↦ toLex I.1) hTne
    have hxImax : x Imax ≠ 0 := (Finset.mem_filter.mp hImax_T).2
    have hF'Imax : F' (ι x) Imax.1 =
        blockProj F' Imax.1 Imax.1 (∑ b : Fin (r Imax), x Imax b • u_w Imax b) := by
      rw [blockProj_sum_apply]
      rw [Finset.sum_eq_single Imax.1]
      · rw [hι_apply, Finset.sum_apply, Finset.sum_eq_single Imax]
        · rw [Pi.single_eq_same]
        · intro J _ hJI
          exact Pi.single_eq_of_ne (fun heq ↦ hJI (Subtype.ext heq.symm)) _
        · intro h
          exact absurd (Finset.mem_univ Imax) h
      · intro J _ hJI
        by_cases hJW : J ∈ WSet
        · let Jw : WSet := ⟨J, hJW⟩
          rcases lt_trichotomy (toLex J) (toLex Imax.1) with hlt | heq | hgt
          · have hnot : ¬ (∀ ν : Fin (q + 1), Imax.1 ν ≤ J ν) := by
              rcases hlt with ⟨ν, _, hν⟩
              exact fun hle ↦ (hle ν).not_gt hν
            have hbp : blockProj F' Imax.1 J = 0 :=
              blockProj_matSpaceTensorPow_eq_zero eU heU_mem eW heW_mem htri q hf_mem
                Imax.1 J hnot
            rw [hbp, LinearMap.zero_apply]
          · exact absurd (toLex.injective heq) hJI
          · have hxJ0 : x Jw = 0 := by
              by_contra hne
              have hle := hImax_max Jw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              exact hle.not_gt hgt
            have hι0 : ι x J = 0 := by
              rw [hι_apply, Finset.sum_apply, Finset.sum_eq_zero]
              intro K _
              by_cases hKJ : K.1 = J
              · have hKeq : K = Jw := Subtype.ext hKJ
                rw [hKeq, hxJ0]
                simp
              · exact Pi.single_eq_of_ne (Ne.symm hKJ) _
            rw [hι0, map_zero]
        · have hι0 : ι x J = 0 := by
            rw [hι_apply, Finset.sum_apply, Finset.sum_eq_zero]
            intro K _
            have hKJ : J ≠ K.1 := fun heq ↦ hJW (heq ▸ K.2)
            exact Pi.single_eq_of_ne hKJ _
          rw [hι0, map_zero]
      · intro h
        exact absurd (Finset.mem_univ Imax.1) h
    have hmulVec : ((A_poly Imax).map (MvPolynomial.eval t)).mulVec (x Imax) = 0 := by
      ext a
      have hxa := congrFun (congrFun (LinearMap.mem_ker.mp hx) Imax) a
      change ℓ_w Imax a (F' (ι x) Imax.1) = 0 at hxa
      rw [hF'Imax, map_sum] at hxa
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A_poly, Matrix.of_apply,
        Pi.zero_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Finset.sum_mul]
      rw [← hxa]
      have hF'eq : F' = ∑ J : WSet, t J • ((tensorPowBlockEquiv eU q).arrowCongr
          (tensorPowBlockEquiv eW q) (f_w J)) := by
        dsimp [F', f]
        rw [map_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [LinearEquiv.map_smul]
      have hbp_sum : blockProj F' Imax.1 Imax.1 =
          ∑ J : WSet, t J • blockProj ((tensorPowBlockEquiv eU q).arrowCongr
            (tensorPowBlockEquiv eW q) (f_w J)) Imax.1 Imax.1 := by
        ext v
        rw [blockProj_apply, hF'eq, LinearMap.sum_apply, Finset.sum_apply]
        simp only [LinearMap.smul_apply, Pi.smul_apply, LinearMap.sum_apply, blockProj_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hbp_sum, LinearMap.sum_apply, map_sum]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      ring
    have hdet_eval : ((A_poly Imax).map (MvPolynomial.eval t)).det ≠ 0 := by
      have hmap : ((A_poly Imax).map (MvPolynomial.eval t)).det =
          MvPolynomial.eval t (A_poly Imax).det :=
        (RingHom.map_det (MvPolynomial.eval t) (A_poly Imax)).symm
      rw [hmap]
      exact ht Imax
    have hker0 := Matrix.mulVec_injective_of_det_ne_zero hdet_eval
    exact hxImax (hker0 (by simpa [Matrix.mulVec_zero] using hmulVec))
  have hcomp_inj : Function.Injective (F'.comp ι) :=
    Function.Injective.of_comp (f := π) hΦ_inj
  have hrank_le : Module.finrank F Coeff ≤ Module.finrank F (LinearMap.range F') := by
    calc Module.finrank F Coeff
        = Module.finrank F (LinearMap.range (F'.comp ι)) :=
            (LinearMap.finrank_range_of_inj hcomp_inj).symm
      _ ≤ Module.finrank F (LinearMap.range F') := by
            refine Submodule.finrank_mono ?_
            rintro _ ⟨x, rfl⟩
            exact ⟨ι x, rfl⟩
  have hrank_f' : Module.finrank F (LinearMap.range F') =
      Module.finrank F (LinearMap.range f) := by
    have hrange : LinearMap.range F' =
        (LinearMap.range f).map (tensorPowBlockEquiv eW q).toLinearMap := by
      ext y
      simp only [F', LinearMap.mem_range, LinearEquiv.arrowCongr_apply, Submodule.mem_map,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨f ((tensorPowBlockEquiv eU q).symm x), ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨tensorPowBlockEquiv eU q u, by simp⟩
    rw [hrange]
    exact LinearEquiv.finrank_map_eq (tensorPowBlockEquiv eW q) (LinearMap.range f)
  have hfin_coeff : Module.finrank F Coeff = ∑ I : WSet, r I := by
    dsimp [Coeff]
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun I _ ↦ Module.finrank_fin_fun F
  have hsum_r : ∑ I ∈ WSet, ∏ ν : Fin (q + 1), Fl.blockDomDim (I ν) ≤
      ∑ I : WSet, 2 * r I := by
    rw [← Finset.sum_attach WSet (f := fun I ↦ ∏ ν : Fin (q + 1), Fl.blockDomDim (I ν))]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    simpa only [r, finrank_wordTensor] using hr_le I
  have hle_max : Module.finrank F (LinearMap.range f) ≤ maxRank (matSpaceTensorPow S q) :=
    le_maxRank hf_mem
  rw [← Finset.mul_sum] at hsum_r
  omega

end WordSetLowerBound

end Papers.arxiv_2611_11550
