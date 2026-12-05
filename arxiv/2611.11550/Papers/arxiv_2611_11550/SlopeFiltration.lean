module

public import Papers.arxiv_2611_11550.SlopeFiltrationCore
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Duality and Symmetry of the Canonical Slope Filtration

This file formalizes duality and symmetry of the canonical slope filtration from Section 4 of
`arXiv:2611.11550v1` (*Linear bound for commuting matrix algebra II* by Caihua Luo, Xu Song,
and Yilin Zeng), and re-exports `TensorExpansion` and `SlopeFiltrationCore`. All results are
proved under standard Lean axioms.

## Main Results

* `IsRatioBalanced.dualMatSpace`:
  ratio-balance is preserved by taking the dual matrix space (`lem:dualbalanced`).
* `dualSlopeFiltration`, `canonicalSlopeFiltration_dualMatSpace`,
  `IsSymmetricMatSpace.domFlag_eq_dualCoannihilator`,
  `IsSymmetricMatSpace.codFlag_eq_dualAnnihilator`,
  `IsSymmetricMatSpace.blockCodDim_eq_blockDomDim_rev`:
  duality and symmetry of the canonical slope filtration (`prop:symmetry`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

/-! ### Duality and Symmetry of the Canonical Slope Filtration -/

section DualityAndSymmetry

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

/-- Ratio-balance is preserved by taking the dual matrix space (`lem:dualbalanced`). -/
theorem IsRatioBalanced.dualMatSpace [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hS : IsRatioBalanced S) :
    IsRatioBalanced (arxiv_2611_11550.dualMatSpace S) := by
  have hDU : 0 < Module.finrank F (Module.Dual F W) := by
    rw [Subspace.dual_finrank_eq]; exact hS.finrank_codomain_pos
  have hDW : 0 < Module.finrank F (Module.Dual F U) := by
    rw [Subspace.dual_finrank_eq]; exact hS.finrank_domain_pos
  rw [isRatioBalanced_def]; refine ⟨hDU, hDW, fun Y ↦ ?_⟩
  let Z : Submodule F W := Y.dualCoannihilator
  let Im : Submodule F (Module.Dual F U) := matSpaceImage (arxiv_2611_11550.dualMatSpace S) Y
  let X : Submodule F U := Im.dualCoannihilator
  have hSX : matSpaceImage S X ≤ Z := by
    rw [matSpaceImage_def, iSup₂_le_iff]; intro s hs
    rw [Submodule.map_le_iff_le_comap]; intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    rw [Submodule.mem_comap, Submodule.mem_dualCoannihilator]; intro φ hφ
    exact hx (s.dualMap φ) (apply_mem_matSpaceImage (dualMap_mem_dualMatSpace hs) hφ)
  have hYZ : (Module.finrank F Y : ℝ) + (Module.finrank F Z : ℝ) = (Module.finrank F W : ℝ) := by
    exact_mod_cast Subspace.finrank_add_finrank_dualCoannihilator_eq Y
  have hImX : (Module.finrank F Im : ℝ) + (Module.finrank F X : ℝ) = (Module.finrank F U : ℝ) := by
    exact_mod_cast Subspace.finrank_add_finrank_dualCoannihilator_eq Im
  have hXZ : (Module.finrank F W : ℝ) / (Module.finrank F U : ℝ) * (Module.finrank F X : ℝ) ≤
      (Module.finrank F Z : ℝ) :=
    (hS.finrank_image_ge X).trans (Nat.cast_le.mpr (Submodule.finrank_mono hSX))
  have hbpos : (0 : ℝ) < Module.finrank F U := Nat.cast_pos.mpr hS.finrank_domain_pos
  have hapos : (0 : ℝ) < Module.finrank F W := Nat.cast_pos.mpr hS.finrank_codomain_pos
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
  nlinarith [div_mul_cancel₀ (Module.finrank F W : ℝ) hbpos.ne',
    mul_le_mul_of_nonneg_left hXZ (div_pos hbpos hapos).le,
    div_mul_cancel₀ (Module.finrank F U : ℝ) hapos.ne']

theorem hasFullSupport_dualMatSpace [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] W)} (hFull : HasFullSupport S) :
    HasFullSupport (dualMatSpace S) := by
  rw [hasFullSupport_iff] at hFull ⊢; refine ⟨fun φ hφ ↦ ?_, ?_⟩
  · ext w
    refine matSpaceImage_induction (P := fun y ↦ φ y = 0) (by simp)
      (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ hx ↦ by rw [map_smul, hx, smul_zero])
      (fun s hs u _ ↦ by
        simpa using congr_arg (fun f : Module.Dual F U ↦ f u)
          (hφ s.dualMap (dualMap_mem_dualMatSpace hs)))
      (hFull.2.symm ▸ Submodule.mem_top)
  · rw [eq_top_iff]; let Im := matSpaceImage (dualMatSpace S) ⊤
    have hco : Im.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).mpr fun u hu ↦
      hFull.1 u fun s hs ↦ by_contra fun hsu ↦ by
        have : Module.Free F W := Module.Free.of_divisionRing F W
        obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F hsu
        rw [Submodule.mem_dualCoannihilator] at hu
        exact hφ (hu (s.dualMap φ) (apply_mem_matSpaceImage (dualMap_mem_dualMatSpace hs) trivial))
    have hfin := Subspace.finrank_add_finrank_dualCoannihilator_eq Im
    rw [hco, finrank_bot, add_zero, ← Subspace.dual_finrank_eq (K := F) (V := U)] at hfin
    exact le_of_eq (Submodule.eq_top_of_finrank_eq hfin).symm

private theorem dualAnnihilator_strictAnti {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : StrictAnti (Submodule.dualAnnihilator : Submodule F V → _) := by
  intro A B hAB
  refine lt_of_le_of_ne (Submodule.dualAnnihilator_anti hAB.le) fun heq ↦ ?_
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  have hlt := Submodule.finrank_lt_finrank_of_lt hAB; rw [heq] at h2; omega

private theorem fin_rev_castSucc {n : ℕ} (i : Fin n) :
    Fin.rev i.castSucc = (Fin.rev i).succ := Fin.ext (by simp; omega)

private theorem fin_rev_succ {n : ℕ} (i : Fin n) :
    Fin.rev i.succ = (Fin.rev i).castSucc := Fin.ext (by simp)

private def dualBlockQuotMap {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (eDual : V' ≃ₗ[F] Module.Dual F V)
    {A : Submodule F V} (B : Submodule F V) {B' : Submodule F V'}
    (hB' : B'.map eDual.toLinearMap = A.dualAnnihilator) (φ : B') :
    (↥B ⧸ A.comap B.subtype) →ₗ[F] F :=
  (A.comap B.subtype).liftQ
    { toFun := fun x ↦ eDual φ.1 x.1
      map_add' := fun _ _ ↦ map_add (eDual φ.1) _ _
      map_smul' := fun _ _ ↦ map_smul (eDual φ.1) _ _ }
    fun x hx ↦ (Submodule.mem_dualAnnihilator _).mp
      (hB' ▸ (⟨φ.1, φ.2, rfl⟩ : eDual φ.1 ∈ B'.map eDual.toLinearMap)) x.1 hx

private def dualBlockQuotLift {V V' : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] (eDual : V' ≃ₗ[F] Module.Dual F V)
    {A B : Submodule F V} {A' B' : Submodule F V'}
    (hA' : A'.map eDual.toLinearMap = B.dualAnnihilator)
    (hB' : B'.map eDual.toLinearMap = A.dualAnnihilator) :
    (↥B' ⧸ A'.comap B'.subtype) →ₗ[F] Module.Dual F (↥B ⧸ A.comap B.subtype) :=
  (A'.comap B'.subtype).liftQ
    { toFun := dualBlockQuotMap eDual B hB'
      map_add' := fun a b ↦ by
        ext x; change eDual (a + b).1 x.1 = eDual a.1 x.1 + eDual b.1 x.1; simp
      map_smul' := fun c a ↦ by
        ext x; change eDual (c • a).1 x.1 = c • eDual a.1 x.1; simp }
    fun φ hφ ↦ by
      ext x
      have hmem : eDual φ.1 ∈ B.dualAnnihilator := hA' ▸ ⟨φ.1, hφ, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mp hmem x.1 x.2

private def dualBlockQuotEquiv {V V' : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
    (eDual : V' ≃ₗ[F] Module.Dual F V) {A B : Submodule F V} {A' B' : Submodule F V'}
    (hAB : A ≤ B) (hA' : A'.map eDual.toLinearMap = B.dualAnnihilator)
    (hB' : B'.map eDual.toLinearMap = A.dualAnnihilator) :
    (↥B' ⧸ A'.comap B'.subtype) ≃ₗ[F] Module.Dual F (↥B ⧸ A.comap B.subtype) :=
  LinearEquiv.ofBijective (dualBlockQuotLift eDual hA' hB') (by
    have hinj : Function.Injective (dualBlockQuotLift eDual hA' hB') :=
      (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        have hev : eDual φ.1 ∈ B.dualAnnihilator := by
          rw [Submodule.mem_dualAnnihilator]; intro v hv
          exact congr_arg (fun ψ : Module.Dual F (↥B ⧸ A.comap B.subtype) ↦
            ψ (Submodule.Quotient.mk ⟨v, hv⟩)) hq
        rw [← hA'] at hev
        obtain ⟨ψ, hψ, hpeq⟩ := hev
        exact eDual.injective hpeq ▸ hψ
    have hleDual : A' ≤ B' := by
      intro x hx
      have hx' : eDual x ∈ B.dualAnnihilator := hA' ▸ ⟨x, hx, rfl⟩
      have hx'' : eDual x ∈ B'.map eDual.toLinearMap :=
        hB' ▸ Submodule.dualAnnihilator_anti hAB hx'
      obtain ⟨y, hy, hyeq⟩ := hx''
      exact eDual.injective hyeq ▸ hy
    have hfin1 : Module.finrank F (↥B' ⧸ A'.comap B'.subtype) + Module.finrank F A' =
        Module.finrank F B' := by
      have hq1 := Submodule.finrank_quotient_add_finrank (A'.comap B'.subtype)
      rwa [(Submodule.comapSubtypeEquivOfLe hleDual).finrank_eq] at hq1
    have hfin2 : Module.finrank F (↥B ⧸ A.comap B.subtype) + Module.finrank F A =
        Module.finrank F B := by
      have hq2 := Submodule.finrank_quotient_add_finrank (A.comap B.subtype)
      rwa [(Submodule.comapSubtypeEquivOfLe hAB).finrank_eq] at hq2
    have hfinA' : Module.finrank F A' = Module.finrank F B.dualAnnihilator := by
      rw [← hA', (eDual.submoduleMap A').finrank_eq]
    have hfinB' : Module.finrank F B' = Module.finrank F A.dualAnnihilator := by
      rw [← hB', (eDual.submoduleMap B').finrank_eq]
    have hfin_eq : Module.finrank F (↥B' ⧸ A'.comap B'.subtype) =
        Module.finrank F (Module.Dual F (↥B ⧸ A.comap B.subtype)) := by
      rw [hfinA', hfinB'] at hfin1
      rw [Subspace.dual_finrank_eq]
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq A
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq B; omega
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩)

private def dualFlagBlockEquiv {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (hmono : Monotone flag)
    (flag' : Fin (n + 1) → Submodule F (Module.Dual F V))
    (hflag' : ∀ j, flag' j = (flag (Fin.rev j)).dualAnnihilator) (i : Fin n) :
    blockQuot flag' i ≃ₗ[F] Module.Dual F (blockQuot flag (Fin.rev i)) :=
  dualBlockQuotEquiv (LinearEquiv.refl F (Module.Dual F V))
    (hmono (Fin.rev i).castSucc_le_succ)
    (by simp [hflag' i.castSucc, fin_rev_castSucc])
    (by simp [hflag' i.succ, fin_rev_succ])

private theorem dualFlagBlockEquiv_apply_mk {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (hmono : Monotone flag)
    (flag' : Fin (n + 1) → Submodule F (Module.Dual F V))
    (hflag' : ∀ j, flag' j = (flag (Fin.rev j)).dualAnnihilator) (i : Fin n)
    (φ : flag' i.succ) (x : flag (Fin.rev i).succ) :
    dualFlagBlockEquiv flag hmono flag' hflag' i
        (Submodule.Quotient.mk φ) (Submodule.Quotient.mk x) =
      φ.1 x.1 := rfl

private theorem dualSlopeFiltration_dual_conj [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) (i : Fin Fl.len) (s : S)
    (φ : (Fl.codFlag (Fin.rev i.succ)).dualAnnihilator)
    (hs : s.1.dualMap φ.1 ∈ (Fl.domFlag (Fin.rev i.succ)).dualAnnihilator) :
    dualFlagBlockEquiv Fl.domFlag Fl.domFlag_strictMono.monotone
        (fun j ↦ (Fl.domFlag (Fin.rev j)).dualAnnihilator) (fun _ ↦ rfl) i
        (Submodule.Quotient.mk ⟨s.1.dualMap φ.1, hs⟩) =
      (blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq (Fin.rev i) s).dualMap
        (dualFlagBlockEquiv Fl.codFlag Fl.codFlag_strictMono.monotone
          (fun j ↦ (Fl.codFlag (Fin.rev j)).dualAnnihilator) (fun _ ↦ rfl) i
          (Submodule.Quotient.mk φ)) := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.dualMap_apply, dualFlagBlockEquiv_apply_mk, blockMapHom_apply_mk]

private def blockQuotMk {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (i : Fin n) (x : flag i.succ) :
    blockQuot flag i :=
  Submodule.Quotient.mk x

private theorem blockQuotMk_add {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (i : Fin n) (x y : flag i.succ) :
    blockQuotMk flag i (x + y) = blockQuotMk flag i x + blockQuotMk flag i y := rfl

private theorem blockQuotMk_smul {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (i : Fin n) (c : F) (x : flag i.succ) :
    blockQuotMk flag i (c • x) = c • blockQuotMk flag i x := rfl

private theorem blockQuotMk_sub {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (i : Fin n) (x y : flag i.succ) :
    blockQuotMk flag i (x - y) = blockQuotMk flag i x - blockQuotMk flag i y := rfl

private theorem blockQuotMk_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ} (flag : Fin (n + 1) → Submodule F V) (i : Fin n) (x : flag i.succ) :
    blockQuotMk flag i x = 0 ↔ x.1 ∈ flag i.castSucc :=
  Submodule.Quotient.mk_eq_zero _

private theorem dualSlopeFiltration_codFlag_eq [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) :
    ∀ k : ℕ, (hk : k < Fl.len + 1) →
      (Fl.domFlag (Fin.rev ⟨k, hk⟩)).dualAnnihilator =
        matSpaceImage (dualMatSpace S) (Fl.codFlag (Fin.rev ⟨k, hk⟩)).dualAnnihilator := by
  intro k; induction k with
  | zero =>
      intro hk
      rw [show (⟨0, hk⟩ : Fin (Fl.len + 1)) = 0 from rfl, Fin.rev_zero,
        Fl.domFlag_last, Fl.codFlag_last]
      simp
  | succ k ih =>
      intro hk; let i : Fin Fl.len := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hprev := ih (Nat.lt_succ_of_lt i.isLt)
      let domFlag : Fin (Fl.len + 1) → Submodule F (Module.Dual F W) :=
        fun j ↦ (Fl.codFlag (Fin.rev j)).dualAnnihilator
      let codFlag : Fin (Fl.len + 1) → Submodule F (Module.Dual F U) :=
        fun j ↦ (Fl.domFlag (Fin.rev j)).dualAnnihilator
      let eDom :=
        dualFlagBlockEquiv Fl.codFlag Fl.codFlag_strictMono.monotone domFlag (fun _ ↦ rfl) i
      let eCod :=
        dualFlagBlockEquiv Fl.domFlag Fl.domFlag_strictMono.monotone codFlag (fun _ ↦ rfl) i
      change codFlag i.succ = matSpaceImage (dualMatSpace S) (domFlag i.succ)
      apply le_antisymm
      · intro ψ hψ
        have hbalDual := (Fl.diagBlock_balanced (Fin.rev i)).dualMatSpace
        have htop : eCod (blockQuotMk codFlag i ⟨ψ, hψ⟩) ∈
            matSpaceImage (dualMatSpace (Fl.diagBlockOf (Fin.rev i))) ⊤ := by
          rw [Fl.diagBlockOf_def (Fin.rev i), hbalDual.matSpaceImage_top]
          exact Submodule.mem_top
        have hlift : ∀ z ∈ matSpaceImage (dualMatSpace (Fl.diagBlockOf (Fin.rev i))) ⊤,
            ∃ w ∈ matSpaceImage (dualMatSpace S) (domFlag i.succ),
              ∃ hw : w ∈ codFlag i.succ, eCod (blockQuotMk codFlag i ⟨w, hw⟩) = z := by
          intro z hz
          refine matSpaceImage_induction
            (P := fun z' ↦ ∃ w ∈ matSpaceImage (dualMatSpace S) (domFlag i.succ),
              ∃ hw : w ∈ codFlag i.succ, eCod (blockQuotMk codFlag i ⟨w, hw⟩) = z')
            ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, map_zero _⟩
            (by rintro _ _ ⟨w₁, hw1, hwc1, rfl⟩ ⟨w₂, hw2, hwc2, rfl⟩
                refine ⟨w₁ + w₂, Submodule.add_mem _ hw1 hw2, Submodule.add_mem _ hwc1 hwc2, ?_⟩
                exact (congrArg eCod (blockQuotMk_add codFlag i ⟨w₁, hwc1⟩ ⟨w₂, hwc2⟩)).trans
                  (map_add _ _ _))
            (by rintro c _ ⟨w, hw, hwc, rfl⟩
                refine ⟨c • w, Submodule.smul_mem _ c hw, Submodule.smul_mem _ c hwc, ?_⟩
                exact (congrArg eCod (blockQuotMk_smul codFlag i c ⟨w, hwc⟩)).trans
                  (map_smul _ _ _))
            (fun f hf x _ ↦ by
              rw [mem_dualMatSpace_iff] at hf; obtain ⟨_, hmem, rfl⟩ := hf
              rw [Fl.diagBlockOf_def (Fin.rev i), mem_diagBlock_iff] at hmem
              obtain ⟨s, rfl⟩ := hmem
              obtain ⟨φ, hφ⟩ := eDom.surjective x
              obtain ⟨φ', rfl⟩ := Submodule.Quotient.mk_surjective _ φ
              have hwC : s.1.dualMap φ'.1 ∈ codFlag i.succ :=
                (Submodule.mem_dualAnnihilator _).mpr fun u hu ↦ by
                  rw [LinearMap.dualMap_apply]
                  have hu' : u ∈ Fl.domFlag (Fin.rev i).castSucc := fin_rev_succ i ▸ hu
                  have hsu : s.1 u ∈ Fl.codFlag (Fin.rev i).castSucc :=
                    (Fl.codFlag_eq _).symm ▸ apply_mem_matSpaceImage s.2 hu'
                  exact (Submodule.mem_dualAnnihilator _).mp φ'.2 _ (fin_rev_succ i ▸ hsu)
              refine ⟨s.1.dualMap φ'.1,
                apply_mem_matSpaceImage (dualMap_mem_dualMatSpace s.2) φ'.2, hwC, ?_⟩
              rw [← hφ]; exact dualSlopeFiltration_dual_conj Fl i s φ' hwC) hz
        obtain ⟨w, hw, hwc, hweq⟩ := hlift _ htop
        have hdiff : blockQuotMk codFlag i ⟨ψ - w, (codFlag i.succ).sub_mem hψ hwc⟩ = 0 :=
          eCod.injective (by
            rw [show (⟨ψ - w, (codFlag i.succ).sub_mem hψ hwc⟩ : codFlag i.succ) =
                ⟨ψ, hψ⟩ - ⟨w, hwc⟩ from rfl,
              blockQuotMk_sub, map_sub, hweq, sub_self, map_zero])
        have hmemA : ψ - w ∈ codFlag i.castSucc :=
          (blockQuotMk_eq_zero codFlag i ⟨ψ - w, (codFlag i.succ).sub_mem hψ hwc⟩).mp hdiff
        have hmemB : ψ - w ∈ matSpaceImage (dualMatSpace S) (domFlag i.succ) := by
          have : ψ - w ∈ matSpaceImage (dualMatSpace S) (domFlag i.castSucc) := hprev ▸ hmemA
          exact matSpaceImage_mono (Submodule.dualAnnihilator_anti
            (Fl.codFlag_strictMono.monotone (Fin.rev_anti i.castSucc_le_succ))) this
        simpa using Submodule.add_mem _ hmemB hw
      · rw [matSpaceImage_def, iSup₂_le_iff]; rintro f hf
        rw [mem_dualMatSpace_iff] at hf; obtain ⟨s, hs, rfl⟩ := hf
        rw [Submodule.map_le_iff_le_comap]; intro φ hφ
        rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]; intro u hu
        rw [LinearMap.dualMap_apply]
        exact (Submodule.mem_dualAnnihilator _).mp hφ (s u)
          (Fl.codFlag_eq _ ▸ apply_mem_matSpaceImage hs hu)

/-- The dual slope filtration $F^*$ of $S^*$ associated to a slope filtration $F$ of $S$. -/
def dualSlopeFiltration [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (Fl : SlopeFiltration S) :
    SlopeFiltration (dualMatSpace S) := by
  let domFlag : Fin (Fl.len + 1) → Submodule F (Module.Dual F W) :=
    fun i ↦ (Fl.codFlag (Fin.rev i)).dualAnnihilator
  let codFlag : Fin (Fl.len + 1) → Submodule F (Module.Dual F U) :=
    fun i ↦ (Fl.domFlag (Fin.rev i)).dualAnnihilator
  have hcod_eq : ∀ i, codFlag i = matSpaceImage (dualMatSpace S) (domFlag i) :=
    fun i ↦ dualSlopeFiltration_codFlag_eq Fl i.val i.isLt
  let eDom : ∀ i : Fin Fl.len, blockQuot domFlag i ≃ₗ[F] Module.Dual F (Fl.blockCod (Fin.rev i)) :=
    fun i ↦ dualFlagBlockEquiv Fl.codFlag Fl.codFlag_strictMono.monotone domFlag (fun _ ↦ rfl) i
  let eCod : ∀ i : Fin Fl.len, blockQuot codFlag i ≃ₗ[F] Module.Dual F (Fl.blockDom (Fin.rev i)) :=
    fun i ↦ dualFlagBlockEquiv Fl.domFlag Fl.domFlag_strictMono.monotone codFlag (fun _ ↦ rfl) i
  have hdiag : ∀ i : Fin Fl.len,
      (diagBlock (dualMatSpace S) domFlag codFlag hcod_eq i).map
          ((eDom i).arrowCongr (eCod i)).toLinearMap =
        dualMatSpace (Fl.diagBlockOf (Fin.rev i)) := by
    intro i; ext t
    rw [Fl.diagBlockOf_def (Fin.rev i)]
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_diagBlock_iff, mem_dualMatSpace_iff]
    constructor
    · rintro ⟨_, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
      rw [mem_dualMatSpace_iff] at hf; obtain ⟨s, hs, rfl⟩ := hf
      refine ⟨blockMapHom S Fl.domFlag Fl.codFlag Fl.codFlag_eq (Fin.rev i) ⟨s, hs⟩,
        ⟨⟨s, hs⟩, rfl⟩, LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
      obtain ⟨φ, rfl⟩ := (eDom i).surjective x
      obtain ⟨φ', rfl⟩ := Submodule.Quotient.mk_surjective _ φ
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply,
        blockMapHom_apply_mk, eDom, eCod, dualFlagBlockEquiv_apply_mk, LinearMap.dualMap_apply]
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨blockMapHom (dualMatSpace S) domFlag codFlag hcod_eq i
        ⟨s.1.dualMap, dualMap_mem_dualMatSpace s.2⟩,
        ⟨⟨s.1.dualMap, dualMap_mem_dualMatSpace s.2⟩, rfl⟩,
        LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
      obtain ⟨φ, rfl⟩ := (eDom i).surjective x
      obtain ⟨φ', rfl⟩ := Submodule.Quotient.mk_surjective _ φ
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
      simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply,
        blockMapHom_apply_mk, eDom, eCod, dualFlagBlockEquiv_apply_mk, LinearMap.dualMap_apply]
  refine
    { len := Fl.len, domFlag := domFlag, codFlag := codFlag,
      domFlag_strictMono := fun _ _ hab ↦
        dualAnnihilator_strictAnti (Fl.codFlag_strictMono (Fin.rev_strictAnti hab)),
      domFlag_zero := by simp [domFlag, Fin.rev_zero, Fl.codFlag_last],
      domFlag_last := by simp [domFlag, Fin.rev_last, Fl.codFlag_zero],
      codFlag_eq := hcod_eq,
      codFlag_strictMono := fun _ _ hab ↦
        dualAnnihilator_strictAnti (Fl.domFlag_strictMono (Fin.rev_strictAnti hab)),
      codFlag_zero := by simp [codFlag, Fin.rev_zero, Fl.domFlag_last],
      codFlag_last := by simp [codFlag, Fin.rev_last, Fl.domFlag_zero],
      diagBlock_balanced := fun i ↦ by
        have hbal := isRatioBalanced_congr (eDom i).symm (eCod i).symm
          (Fl.diagBlock_balanced (Fin.rev i)).dualMatSpace
        rw [← Fl.diagBlockOf_def (Fin.rev i), ← hdiag i] at hbal
        have hid : ((diagBlock (dualMatSpace S) domFlag codFlag hcod_eq i).map
            ((eDom i).arrowCongr (eCod i)).toLinearMap).map
              ((eDom i).symm.arrowCongr (eCod i).symm).toLinearMap =
            diagBlock (dualMatSpace S) domFlag codFlag hcod_eq i := by
          ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          constructor
          · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
            convert hg using 1; ext x; simp
          · intro hf
            refine ⟨((eDom i).arrowCongr (eCod i)) f, ⟨f, hf, rfl⟩, ?_⟩
            ext x; simp
        rwa [hid] at hbal
      slopes_strictMono := fun a b hab ↦ by
        change (Module.finrank F (blockQuot codFlag a) : ℝ) /
            (Module.finrank F (blockQuot domFlag a) : ℝ) <
          (Module.finrank F (blockQuot codFlag b) : ℝ) /
            (Module.finrank F (blockQuot domFlag b) : ℝ)
        rw [(eDom a).finrank_eq, (eCod a).finrank_eq, (eDom b).finrank_eq, (eCod b).finrank_eq,
          Subspace.dual_finrank_eq, Subspace.dual_finrank_eq,
          Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
        have hdiv : ∀ x y : ℝ, x / y = (y / x)⁻¹ := fun x y ↦ (inv_div y x).symm
        rw [hdiv (Module.finrank F (Fl.blockDom (Fin.rev a)) : ℝ),
          hdiv (Module.finrank F (Fl.blockDom (Fin.rev b)) : ℝ)]
        exact inv_strictAnti₀ (Fl.slope_pos (Fin.rev b))
          (Fl.slope_lt_slope (Fin.rev_strictAnti hab)) }

theorem canonicalSlopeFiltration_dualMatSpace [FiniteDimensional F U] [FiniteDimensional F W]
    {S : Submodule F (U →ₗ[F] W)} (hFull : HasFullSupport S)
    (hU : 0 < Module.finrank F U) (hW : 0 < Module.finrank F W) :
    canonicalSlopeFiltration (dualMatSpace S) (hasFullSupport_dualMatSpace hFull)
        (by rw [Subspace.dual_finrank_eq]; exact hW)
        (by rw [Subspace.dual_finrank_eq]; exact hU) =
      dualSlopeFiltration (canonicalSlopeFiltration S hFull hU hW) :=
  slopeFiltration_ext (by rw [Subspace.dual_finrank_eq]; exact hW) _ _

section Symmetry

private theorem evalEquiv_map_eq_dualMatSpace [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] Module.Dual F U)} (hSym : IsSymmetricMatSpace S) :
    S.map ((Module.evalEquiv F U).arrowCongr (LinearEquiv.refl F (Module.Dual F U))).toLinearMap =
      dualMatSpace S := by
  let ev := Module.evalEquiv F U
  ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_dualMatSpace_iff]; constructor
  · rintro ⟨s, hs, rfl⟩; refine ⟨s, hs, ?_⟩; ext ψ u; obtain ⟨x, rfl⟩ := ev.surjective ψ
    have hsym := (isSymmetricMatSpace_iff_dualMap S).mp hSym s hs
    have h1 : (ev.arrowCongr (LinearEquiv.refl F (Module.Dual F U))) s (ev x) u = s x u := by
      rw [LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, ev.symm_apply_apply]
    rw [h1, LinearMap.dualMap_apply]
    exact (congr_arg (fun g : U →ₗ[F] Module.Dual F U ↦ g u x) hsym.symm).trans rfl
  · rintro ⟨s, hs, rfl⟩; refine ⟨s, hs, ?_⟩; ext ψ u; obtain ⟨x, rfl⟩ := ev.surjective ψ
    have hsym := (isSymmetricMatSpace_iff_dualMap S).mp hSym s hs
    have h1 : (ev.arrowCongr (LinearEquiv.refl F (Module.Dual F U))) s (ev x) u = s x u := by
      rw [LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, ev.symm_apply_apply]
    rw [h1, LinearMap.dualMap_apply]
    exact (congr_arg (fun g : U →ₗ[F] Module.Dual F U ↦ g u x) hsym).trans rfl

private theorem canonicalSlopeFiltration_symmetric_eq [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] Module.Dual F U)} (hSym : IsSymmetricMatSpace S)
    (hFull : HasFullSupport S) (hU : 0 < Module.finrank F U) :
    let Fl := canonicalSlopeFiltration S hFull hU (by rw [Subspace.dual_finrank_eq]; exact hU)
    (Fl.mapEquiv (Module.evalEquiv F U) (LinearEquiv.refl F (Module.Dual F U))).castSubmodule
        (evalEquiv_map_eq_dualMatSpace hSym) = dualSlopeFiltration Fl := by
  refine slopeFiltration_ext ?_ _ _
  rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]; exact hU

/-- Symmetry of the domain flag of the canonical slope filtration of a symmetric matrix space
(`prop:symmetry`). -/
theorem IsSymmetricMatSpace.domFlag_eq_dualCoannihilator [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] Module.Dual F U)} (hSym : IsSymmetricMatSpace S)
    (hFull : HasFullSupport S) (hU : 0 < Module.finrank F U) :
    let Fl := canonicalSlopeFiltration S hFull hU (by rw [Subspace.dual_finrank_eq]; exact hU)
    ∀ i : Fin (Fl.len + 1), Fl.domFlag i = (Fl.codFlag (Fin.rev i)).dualCoannihilator := by
  intro Fl i; have hEq := canonicalSlopeFiltration_symmetric_eq hSym hFull hU
  have hfn : ∀ {A B : SlopeFiltration (dualMatSpace S)} (hAB : A = B)
      (k : Fin (A.len + 1)) (k' : Fin (B.len + 1)),
      k.val = k'.val → A.domFlag k = B.domFlag k' := fun hAB k k' hk ↦ by
    subst hAB; exact congrArg _ (Fin.ext hk)
  have hlen : ((Fl.mapEquiv (Module.evalEquiv F U)
      (LinearEquiv.refl F (Module.Dual F U))).castSubmodule
        (evalEquiv_map_eq_dualMatSpace hSym)).len = Fl.len :=
    (castSubmodule_len (evalEquiv_map_eq_dualMatSpace hSym) _).trans (mapEquiv_len _ _ _)
  have hdom : (Fl.domFlag i).map (Module.evalEquiv F U).toLinearMap =
      (Fl.codFlag (Fin.rev i)).dualAnnihilator := by
    have h := hfn hEq (Fin.cast (congrArg (· + 1) hlen.symm) i) i (by simp)
    have h' := (castSubmodule_domFlag_val (evalEquiv_map_eq_dualMatSpace hSym)
      (Fl.mapEquiv (Module.evalEquiv F U) (LinearEquiv.refl F (Module.Dual F U)))
      (Fin.cast (congrArg (· + 1) hlen.symm) i)
      (Fin.cast (congrArg (· + 1) (mapEquiv_len _ _ _).symm) i) (by simp)).symm.trans h
    rw [mapEquiv_domFlag_val _ _ _ _ i (by simp)] at h'
    exact h'
  ext u
  have hev : u ∈ Fl.domFlag i ↔ Module.evalEquiv F U u ∈
      (Fl.domFlag i).map (Module.evalEquiv F U).toLinearMap :=
    ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, heqv⟩ ↦ (Module.evalEquiv F U).injective heqv ▸ hv⟩
  rw [hev, hdom]; rfl

/-- Symmetry of the codomain flag of the canonical slope filtration of a symmetric matrix space
(`prop:symmetry`). -/
theorem IsSymmetricMatSpace.codFlag_eq_dualAnnihilator [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] Module.Dual F U)} (hSym : IsSymmetricMatSpace S)
    (hFull : HasFullSupport S) (hU : 0 < Module.finrank F U) :
    let Fl := canonicalSlopeFiltration S hFull hU (by rw [Subspace.dual_finrank_eq]; exact hU)
    ∀ i : Fin (Fl.len + 1), Fl.codFlag i = (Fl.domFlag (Fin.rev i)).dualAnnihilator := by
  intro Fl i; have hEq := canonicalSlopeFiltration_symmetric_eq hSym hFull hU
  have hfn : ∀ {A B : SlopeFiltration (dualMatSpace S)} (hAB : A = B)
      (k : Fin (A.len + 1)) (k' : Fin (B.len + 1)),
      k.val = k'.val → A.codFlag k = B.codFlag k' := fun hAB k k' hk ↦ by
    subst hAB; exact congrArg _ (Fin.ext hk)
  have hlen : ((Fl.mapEquiv (Module.evalEquiv F U)
      (LinearEquiv.refl F (Module.Dual F U))).castSubmodule
        (evalEquiv_map_eq_dualMatSpace hSym)).len = Fl.len :=
    (castSubmodule_len (evalEquiv_map_eq_dualMatSpace hSym) _).trans (mapEquiv_len _ _ _)
  have h := hfn hEq (Fin.cast (congrArg (· + 1) hlen.symm) i) i (by simp)
  have h' := (castSubmodule_codFlag_val (evalEquiv_map_eq_dualMatSpace hSym)
    (Fl.mapEquiv (Module.evalEquiv F U) (LinearEquiv.refl F (Module.Dual F U)))
    (Fin.cast (congrArg (· + 1) hlen.symm) i)
    (Fin.cast (congrArg (· + 1) (mapEquiv_len _ _ _).symm) i) (by simp)).symm.trans h
  rw [mapEquiv_codFlag_val _ _ _ _ i (by simp)] at h'
  simpa [dualSlopeFiltration] using h'

/-- Reversal symmetry of block dimensions for a symmetric matrix space (`prop:symmetry`). -/
theorem IsSymmetricMatSpace.blockCodDim_eq_blockDomDim_rev [FiniteDimensional F U]
    {S : Submodule F (U →ₗ[F] Module.Dual F U)} (hSym : IsSymmetricMatSpace S)
    (hFull : HasFullSupport S) (hU : 0 < Module.finrank F U) :
    let Fl := canonicalSlopeFiltration S hFull hU (by rw [Subspace.dual_finrank_eq]; exact hU)
    ∀ i : Fin Fl.len, Fl.blockCodDim i = Fl.blockDomDim (Fin.rev i) := by
  intro Fl i; have hcod := IsSymmetricMatSpace.codFlag_eq_dualAnnihilator hSym hFull hU
  have hq1 := finrank_blockQuot Fl.codFlag Fl.codFlag_strictMono.monotone i
  have hq2 := finrank_blockQuot Fl.domFlag Fl.domFlag_strictMono.monotone (Fin.rev i)
  have hc0 : Module.finrank F (Fl.codFlag i.castSucc) =
      Module.finrank F (Fl.domFlag (Fin.rev i).succ).dualAnnihilator := by
    rw [hcod i.castSucc, fin_rev_castSucc]
  have hc1 : Module.finrank F (Fl.codFlag i.succ) =
      Module.finrank F (Fl.domFlag (Fin.rev i).castSucc).dualAnnihilator := by
    rw [hcod i.succ, fin_rev_succ]
  have hd0 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Fl.domFlag (Fin.rev i).castSucc)
  have hd1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Fl.domFlag (Fin.rev i).succ)
  change Fl.blockCodDim i + Module.finrank F (Fl.codFlag i.castSucc) =
    Module.finrank F (Fl.codFlag i.succ) at hq1
  change Fl.blockDomDim (Fin.rev i) + Module.finrank F (Fl.domFlag (Fin.rev i).castSucc) =
    Module.finrank F (Fl.domFlag (Fin.rev i).succ) at hq2
  omega

end Symmetry

end DualityAndSymmetry

end Papers.arxiv_2611_11550
