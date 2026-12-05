module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.IdentityTheorem
public import Papers.arxiv_2606_20126.DomainBlowup

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Main Classification Theorem, Image Domain, and Maximal Extensions

Formalization of Section 1 and Section 4 of Peter Šemrl's paper, proved under standard Lean
axioms:

* `theorem_main`: every order embedding `φ : U → S_n` (`n ≥ 2`) on a matrix domain `U` with
  `0 ∈ U` and `φ(0) = 0` satisfies `U ⊆ U_A` and `φ(X) = T (X A + I)⁻¹ X Tᵀ` (`\ref{main}`,
  `\ref{form}`).
* `corollary_konzul`: for any order embedding `φ : U → S_n` on a matrix domain (`n ≥ 2`), the
  image `φ(U)` is a matrix domain and `φ : U → φ(U)` is a homeomorphism and order isomorphism
  (`\ref{konzul}`).
* `IsOrderEmbeddingExtension`, `IsMaximalOrderEmbedding`, `corollary_glavposl`: existence and
  uniqueness of the maximal extension `ψ : W → S_n` of any order embedding on a matrix domain
  (`n ≥ 2`), together with boundary norm blow-up `‖ψ(X_k)‖ → ∞` when `W ≠ S_n` (`\ref{glavposl}`).

## Main declarations

* `mobiusSymmDomainU`, `coe_mobiusSymmDomainU`, `mobiusSymmDomainU_isOrderEmbedding`:
  symmetric-matrix Möbius action on `domainU A`.
* `theorem_main` (`\ref{main}`, `\ref{form}`).
* `corollary_konzul` (`\ref{konzul}`).
* `IsOrderEmbeddingExtension`, `IsMaximalOrderEmbedding`, `corollary_glavposl` (`\ref{glavposl}`).

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 1 (`Theorem \ref{main}`, lines 126–132; proof lines 1156–1176): `theorem_main`.
* Section 1 (`Corollary \ref{konzul}`, lines 136–138): `corollary_konzul`.
* Section 3 (`lines 1067–1068`) & Section 4 (`Corollary \ref{glavposl}`, lines 1180–1184):
  `IsOrderEmbeddingExtension`, `IsMaximalOrderEmbedding`, `corollary_glavposl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section MobiusAndAffineHelpers

/-- The symmetric-matrix Möbius action `X ↦ T * ψ_A(X) * Tᵀ` on `domainU A`. -/
@[expose] noncomputable def mobiusSymmDomainU {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (A : SymmetricMatrix n) (X : domainU A) : SymmetricMatrix n :=
  symmConj T (psiSymmDomainU A X)

theorem mobiusSymmDomainU_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (A : SymmetricMatrix n) (X : domainU A) :
    mobiusSymmDomainU T A X = symmConj T (psiSymmDomainU A X) :=
  rfl

@[simp, grind =]
theorem coe_mobiusSymmDomainU {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (A : SymmetricMatrix n) (X : domainU A) :
    ((mobiusSymmDomainU T A X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      mobiusMat T A X.1 := by
  simp only [mobiusSymmDomainU_def, coe_symmConj, coe_psiSymmDomainU, coe_psiSymm, psiMat_def,
    mobiusMat_def, Matrix.mul_assoc]

/-- For invertible `T`, `mobiusSymmDomainU T A` is continuous on `domainU A`. -/
theorem continuous_mobiusSymmDomainU {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (A : SymmetricMatrix n) :
    Continuous (mobiusSymmDomainU T A) := by
  have hfun : mobiusSymmDomainU T A =
      fun X ↦ symmConj T (psiSymmHomeomorphDomainU A X : SymmetricMatrix n) := rfl
  rw [hfun]
  exact ((continuous_symmConj T).comp continuous_subtype_val).comp
    (psiSymmHomeomorphDomainU A).continuous

/-- For invertible `T`, `mobiusSymmDomainU T A` is an order embedding on `domainU A`. -/
theorem mobiusSymmDomainU_isOrderEmbedding {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (A : SymmetricMatrix n) :
    IsOrderEmbeddingOn (domainU A) (mobiusSymmDomainU T A) := by
  rw [isOrderEmbeddingOn_iff]
  intro X Y
  change X.1 ≤ Y.1 ↔ symmConj T (psiSymmDomainU A X) ≤ symmConj T (psiSymmDomainU A Y)
  rw [symmConj_le_iff_of_isUnit hT]
  exact (psiSymm_isOrderIsoOn_domainU A).2 X Y

private lemma isUnit_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) : IsUnit (c • T) := by
  let _ : Invertible T := hT.invertible
  refine ⟨⟨c • T, c⁻¹ • T⁻¹, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_inv_of_invertible]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.inv_mul_of_invertible]

private lemma smul_mem_domainW_iff {n : ℕ} {a : ℝ} {A X : SymmetricMatrix n} :
    a • X ∈ domainW A ↔ X ∈ domainW (a • A) := by
  rw [mem_domainW_iff, mem_domainW_iff]
  have hmat : ((a • X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) * A + 1 =
      (X : Matrix (Fin n) (Fin n) ℝ) * ((a • A : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ) + 1 := by
    simp
  rw [hmat]

private lemma smul_mem_domainU_iff {n : ℕ} {a : ℝ} (ha : 0 < a) {A X : SymmetricMatrix n} :
    a • X ∈ domainU A ↔ X ∈ domainU (a • A) := by
  have himg : ∀ (c : ℝ) (hc : c ≠ 0) (B Y : SymmetricMatrix n),
      Y ∈ domainU (c • B) → c • Y ∈ domainU B := fun c hc B Y hY ↦ by
    let e : SymmetricMatrix n ≃ₜ SymmetricMatrix n :=
      { toFun := fun Z ↦ c • Z
        invFun := fun Z ↦ c⁻¹ • Z
        left_inv := fun Z ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        right_inv := fun Z ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        continuous_toFun := (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ c).smul
          continuous_id
        continuous_invFun := (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ c⁻¹).smul
          continuous_id }
    have hpre : IsPreconnected (e '' domainU (c • B)) :=
      (isMatrixDomain_domainU (c • B)).isConnected.isPreconnected.image e e.continuous.continuousOn
    have h0 : (0 : SymmetricMatrix n) ∈ e '' domainU (c • B) :=
      ⟨0, zero_mem_domainU (c • B), by simp [e]⟩
    have hsub : e '' domainU (c • B) ⊆ domainW B := by
      rintro _ ⟨Z, hZ, rfl⟩
      exact smul_mem_domainW_iff.mpr (domainU_subset_domainW (c • B) hZ)
    exact (hpre.subset_connectedComponentIn h0 hsub) ⟨Y, hY, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ himg a ha.ne' A X h⟩
  have hinv := himg a⁻¹ (inv_ne_zero ha.ne') (a • A) (a • X) ?_
  · rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hinv
  · simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using h

private lemma mobiusMat_smul {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (T : Matrix (Fin n) (Fin n) ℝ) (A X : Matrix (Fin n) (Fin n) ℝ) :
    mobiusMat T A (a • X) = mobiusMat (Real.sqrt a • T) (a • A) X := by
  rw [mobiusMat_def, mobiusMat_def, Matrix.transpose_smul]
  have hmul : (a • X) * A + 1 = X * (a • A) + 1 := by simp
  rw [hmul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt ha]

private lemma symmConj_mobiusMat {n : ℕ} (C T A X : Matrix (Fin n) (Fin n) ℝ) :
    C * mobiusMat T A X * Cᵀ = mobiusMat (C * T) A X := by
  simp only [mobiusMat_def, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma posDef_smul_add_smul {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : M₁.PosDef) (h₂ : M₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • M₁ + b • M₂).PosDef := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hba : 0 ≤ 1 - a := hb
  by_cases ha0 : a = 0
  · subst ha0; simpa using h₂
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact (h₁.smul ha_pos).add_posSemidef (h₂.posSemidef.smul hba)

private lemma convex_openMatrixInterval {n : ℕ} (A B : SymmetricMatrix n) :
    Convex ℝ (OpenMatrixInterval A B) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff] at hX hY ⊢
  refine ⟨?_, ?_⟩
  · have hmat : ((a • X + b • Y : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - A =
        a • ((X : Matrix (Fin n) (Fin n) ℝ) - A) +
          b • ((Y : Matrix (Fin n) (Fin n) ℝ) - A) := by
      have h1 : (A : Matrix (Fin n) (Fin n) ℝ) = a • (A : Matrix (Fin n) (Fin n) ℝ) + b • A := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rhs; rw [h1]
      ext i j; simp; ring
    rw [hmat]
    exact posDef_smul_add_smul hX.1 hY.1 ha hb hab
  · have hmat : (B : Matrix (Fin n) (Fin n) ℝ) -
        ((a • X + b • Y : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
        a • ((B : Matrix (Fin n) (Fin n) ℝ) - X) +
          b • ((B : Matrix (Fin n) (Fin n) ℝ) - Y) := by
      have h1 : (B : Matrix (Fin n) (Fin n) ℝ) = a • (B : Matrix (Fin n) (Fin n) ℝ) + b • B := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => lhs; rw [h1]
      ext i j; simp; ring
    rw [hmat]
    exact posDef_smul_add_smul hX.2 hY.2 ha hb hab

private lemma smul_le_smul_iff_pos_symm {n : ℕ} {a : ℝ} (ha : 0 < a)
    {X Y : SymmetricMatrix n} :
    a • X ≤ a • Y ↔ X ≤ Y := by
  rw [symm_le_iff, symm_le_iff, coe_smul_symm, coe_smul_symm, ← smul_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul ha.le⟩
  have h' := h.smul (inv_pos.mpr ha).le
  rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h'

private noncomputable def homeomorph_smul_pos {n : ℕ} {a : ℝ} (ha : 0 < a) :
    SymmetricMatrix n ≃ₜ SymmetricMatrix n where
  toFun := fun X ↦ a • X
  invFun := fun X ↦ a⁻¹ • X
  left_inv := fun X ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  right_inv := fun X ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  continuous_toFun := (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ a).smul
    continuous_id
  continuous_invFun := (continuous_const : Continuous fun _ : SymmetricMatrix n ↦ a⁻¹).smul
    continuous_id

private lemma isMatrixDomain_preimage_smul {n : ℕ} {U : Set (SymmetricMatrix n)}
    (hU : IsMatrixDomain U) {a : ℝ} (ha : 0 < a) :
    IsMatrixDomain {X : SymmetricMatrix n | a • X ∈ U} := by
  let e := homeomorph_smul_pos (n := n) ha
  have hpre : {X : SymmetricMatrix n | a • X ∈ U} = e ⁻¹' U := by ext X; rfl
  have himg : e ⁻¹' U = e.symm '' U := by
    ext Y
    exact ⟨fun h ↦ ⟨e Y, h, e.symm_apply_apply Y⟩,
      fun ⟨Z, hZ, hZY⟩ ↦ by rw [← hZY, Set.mem_preimage, e.apply_symm_apply]; exact hZ⟩
  rw [hpre]
  refine ⟨hU.isOpen.preimage e.continuous, ?_⟩
  rw [himg]
  exact hU.isConnected.image e.symm e.symm.continuous.continuousOn

private lemma isMatrixDomain_translate {n : ℕ} {U : Set (SymmetricMatrix n)}
    (hU : IsMatrixDomain U) (C : SymmetricMatrix n) :
    IsMatrixDomain {X : SymmetricMatrix n | X + C ∈ U} := by
  let e := Homeomorph.addRight C
  have hpre : {X : SymmetricMatrix n | X + C ∈ U} = e ⁻¹' U := by ext X; rfl
  have himg : e ⁻¹' U = e.symm '' U := by
    ext Y
    exact ⟨fun h ↦ ⟨e Y, h, e.symm_apply_apply Y⟩,
      fun ⟨Z, hZ, hZY⟩ ↦ by rw [← hZY, Set.mem_preimage, e.apply_symm_apply]; exact hZ⟩
  rw [hpre]
  refine ⟨hU.isOpen.preimage e.continuous, ?_⟩
  rw [himg]
  exact hU.isConnected.image e.symm e.symm.continuous.continuousOn

private lemma half_one_mem_openMatrixInterval_main {n : ℕ} :
    ((1 / 2 : ℝ) • (1 : SymmetricMatrix n)) ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨?_, ?_⟩
  · rw [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm]
    exact Matrix.PosDef.one.smul (by norm_num)
  · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
        ((1 / 2 : ℝ) • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (1 / 2 : ℝ) • 1 := by
      ext i j; simp; ring
    rw [hmat]
    exact Matrix.PosDef.one.smul (by norm_num)

private lemma norm_atTop_add_const {n : ℕ} {f : ℕ → SymmetricMatrix n}
    (hf : Filter.Tendsto (fun k ↦ ‖(f k : Matrix (Fin n) (Fin n) ℝ)‖)
      Filter.atTop Filter.atTop) (K : SymmetricMatrix n) :
    Filter.Tendsto (fun k ↦ ‖((f k + K : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)‖)
      Filter.atTop Filter.atTop := by
  have hle : ∀ k : ℕ, ‖(f k : Matrix (Fin n) (Fin n) ℝ)‖ -
      ‖(K : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      ‖((f k + K : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)‖ := fun k ↦ by
    have htri := norm_add_le ((f k : Matrix (Fin n) (Fin n) ℝ) + K) (-K)
    simp only [add_neg_cancel_right, norm_neg] at htri
    rw [coe_add_symm]
    linarith
  have hsub : Filter.Tendsto (fun k ↦ ‖(f k : Matrix (Fin n) (Fin n) ℝ)‖ -
      ‖(K : Matrix (Fin n) (Fin n) ℝ)‖) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      hf.atTop_add (tendsto_const_nhds (x := -‖(K : Matrix (Fin n) (Fin n) ℝ)‖))
  exact Filter.tendsto_atTop_mono hle hsub

end MobiusAndAffineHelpers

section CoreExtensionLemma

/-- If `W` and `V` are matrix domains sharing a nonempty open subset `B`, `ψ` on `W` agrees
with `ξ` on `V` along `B`, and `‖ψ(X_k)‖ → ∞` along any sequence in `W` approaching a limit
outside `W`, then `V ⊆ W` and `ξ` agrees with `ψ` on `V`. -/
private lemma extension_subset_and_eq_of_blowup {n : ℕ} (hn : 2 ≤ n)
    {W V B : Set (SymmetricMatrix n)} (hW : IsMatrixDomain W) (hV : IsMatrixDomain V)
    (hB_open : IsOpen B) (hB_conn : IsConnected B) (hBW : B ⊆ W) (hBV : B ⊆ V)
    {ψ : W → SymmetricMatrix n} {ξ : V → SymmetricMatrix n}
    (hψ : IsOrderEmbeddingOn W ψ) (hξ : IsOrderEmbeddingOn V ξ)
    (hagree : ∀ (X : SymmetricMatrix n) (hXW : X ∈ W) (hXV : X ∈ V),
      X ∈ B → ψ ⟨X, hXW⟩ = ξ ⟨X, hXV⟩)
    (hblow : ∀ (Xseq : ℕ → SymmetricMatrix n) (hXseq : ∀ k : ℕ, Xseq k ∈ W)
      (X : SymmetricMatrix n), X ∉ W → Filter.Tendsto Xseq Filter.atTop (nhds X) →
      Filter.Tendsto (fun k ↦ ‖(ψ ⟨Xseq k, hXseq k⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop) :
    ∃ hVW : V ⊆ W, ∀ X : V, ξ X = ψ ⟨X.1, hVW X.2⟩ := by
  obtain ⟨Z, hZB⟩ := hB_conn.nonempty
  let U₀ : Set (SymmetricMatrix n) := connectedComponentIn (V ∩ W) Z
  have hVW_open : IsOpen (V ∩ W) := hV.isOpen.inter hW.isOpen
  have hU₀_open : IsOpen U₀ := hVW_open.connectedComponentIn
  have hU₀_sub_VW : U₀ ⊆ V ∩ W := connectedComponentIn_subset (V ∩ W) Z
  have hU₀_sub_V : U₀ ⊆ V := hU₀_sub_VW.trans Set.inter_subset_left
  have hU₀_sub_W : U₀ ⊆ W := hU₀_sub_VW.trans Set.inter_subset_right
  have hB_sub_U₀ : B ⊆ U₀ :=
    hB_conn.isPreconnected.subset_connectedComponentIn hZB (Set.subset_inter hBV hBW)
  have hU₀_dom : IsMatrixDomain U₀ :=
    ⟨hU₀_open, ⟨⟨Z, hB_sub_U₀ hZB⟩, isPreconnected_connectedComponentIn⟩⟩
  let ψ₀ : U₀ → SymmetricMatrix n := fun X ↦ ψ ⟨X.1, hU₀_sub_W X.2⟩
  let ξ₀ : U₀ → SymmetricMatrix n := fun X ↦ ξ ⟨X.1, hU₀_sub_V X.2⟩
  have hψ₀_emb : IsOrderEmbeddingOn U₀ ψ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact isOrderEmbeddingOn_iff.mp hψ ⟨X.1, hU₀_sub_W X.2⟩ ⟨Y.1, hU₀_sub_W Y.2⟩
  have hξ₀_emb : IsOrderEmbeddingOn U₀ ξ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact isOrderEmbeddingOn_iff.mp hξ ⟨X.1, hU₀_sub_V X.2⟩ ⟨Y.1, hU₀_sub_V Y.2⟩
  have hU₀_eq : ψ₀ = ξ₀ := theorem_mmjm hn hU₀_dom hB_open hB_conn.nonempty hB_sub_U₀
    hψ₀_emb hξ₀_emb fun X hXB ↦ hagree X.1 (hU₀_sub_W X.2) (hU₀_sub_V X.2) hXB
  have hVW : V ⊆ W := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨E, hEV, hEW⟩ := hnot
    obtain ⟨γ, hγV⟩ := hV.isPathConnected.joinedIn Z (hBV hZB) E hEV
    let K : Set unitInterval := {t : unitInterval | γ t ∉ U₀}
    have hK_closed : IsClosed K := hU₀_open.isClosed_compl.preimage γ.continuous
    have hK_ne : K.Nonempty := ⟨1, fun h1U₀ ↦ hEW (hU₀_sub_W (γ.target ▸ h1U₀))⟩
    let KR : Set ℝ := Subtype.val '' K
    have hKR_compact : IsCompact KR := hK_closed.isCompact.image continuous_subtype_val
    have hKR_ne : KR.Nonempty := hK_ne.image _
    obtain ⟨t₀r, ht₀r_mem, ht₀r_min⟩ := hKR_compact.exists_isLeast hKR_ne
    obtain ⟨t₀, ht₀_mem, ht₀_val⟩ := ht₀r_mem
    have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by
      refine lt_of_le_of_ne t₀.2.1 (fun h0 ↦ ?_)
      have ht0_eq : t₀ = 0 := Subtype.ext h0.symm
      rw [ht0_eq] at ht₀_mem
      exact ht₀_mem (γ.source.symm ▸ hB_sub_U₀ hZB)
    have ht₀_not_W : γ t₀ ∉ W := by
      intro hmemW
      have hmemVW : γ t₀ ∈ V ∩ W := ⟨hγV t₀, hmemW⟩
      obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hVW_open (γ t₀) hmemVW
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousAt_iff.mp γ.continuous.continuousAt r hr
      let s_val : ℝ := max 0 ((t₀ : ℝ) - min ((t₀ : ℝ) / 2) (δ / 2))
      have hs_Icc : s_val ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _,
          max_le zero_le_one (by linarith [t₀.2.2, lt_min (half_pos ht₀_pos) (half_pos hδ_pos)])⟩
      let s : unitInterval := ⟨s_val, hs_Icc⟩
      have hs_lt : s < t₀ := by
        change s_val < (t₀ : ℝ)
        rw [max_lt_iff]
        exact ⟨ht₀_pos, by linarith [lt_min (half_pos ht₀_pos) (half_pos hδ_pos)]⟩
      have hs_U₀ : γ s ∈ U₀ := by
        by_contra hnotU₀
        have hs_KR : (s : ℝ) ∈ KR := ⟨s, hnotU₀, rfl⟩
        have hle := ht₀r_min hs_KR
        rw [← ht₀_val] at hle
        exact (show (s : ℝ) < (t₀ : ℝ) from hs_lt).not_ge hle
      have hs_dist : dist s t₀ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_neg (sub_neg.mpr (show (s : ℝ) < (t₀ : ℝ) from hs_lt))]
        have h1 : (t₀ : ℝ) - s_val ≤ min ((t₀ : ℝ) / 2) (δ / 2) := by
          have : (t₀ : ℝ) - min ((t₀ : ℝ) / 2) (δ / 2) ≤ s_val := le_max_right _ _
          linarith
        have h2 := h1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
        change -(s_val - (t₀ : ℝ)) < δ
        linarith
      have hγs_ball : γ s ∈ Metric.ball (γ t₀) r := hδ_ball hs_dist
      have hball_pre : IsPreconnected (Metric.ball (γ t₀) r) :=
        (convex_ball (γ t₀) r).isPreconnected
      have hcomp_eq : connectedComponentIn (V ∩ W) (γ s) = U₀ :=
        (connectedComponentIn_eq (by simpa only [U₀] using hs_U₀)).symm
      have ht₀_U₀ : γ t₀ ∈ U₀ := by
        rw [← hcomp_eq]
        exact (hball_pre.subset_connectedComponentIn hγs_ball hball_sub) (Metric.mem_ball_self hr)
      exact ht₀_mem ht₀_U₀
    let rSeq : ℕ → unitInterval := fun k ↦
      ⟨((k : ℝ) / ((k : ℝ) + 1)) * (t₀ : ℝ),
        ⟨mul_nonneg (by positivity) t₀.2.1,
          (mul_le_mul (div_le_one_of_le₀ (by linarith) (by positivity)) t₀.2.2 t₀.2.1
            zero_le_one).trans_eq (one_mul 1)⟩⟩
    have hr_lt : ∀ k : ℕ, rSeq k < t₀ := fun k ↦ by
      change ((k : ℝ) / ((k : ℝ) + 1)) * (t₀ : ℝ) < (t₀ : ℝ)
      have hlt1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hr_U₀ : ∀ k : ℕ, γ (rSeq k) ∈ U₀ := fun k ↦ by
      by_contra hnotU₀
      have hmem : ((rSeq k : unitInterval) : ℝ) ∈ KR := ⟨rSeq k, hnotU₀, rfl⟩
      have hle := ht₀r_min hmem
      rw [← ht₀_val] at hle
      exact (show (rSeq k : ℝ) < (t₀ : ℝ) from hr_lt k).not_ge hle
    have hr_tend : Filter.Tendsto rSeq Filter.atTop (nhds t₀) := by
      rw [tendsto_subtype_rng]
      have hfrac : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
            Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1))
            Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub h0
        refine h1.congr fun k ↦ ?_
        have hden : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      simpa using hfrac.mul tendsto_const_nhds
    have hγ_tend : Filter.Tendsto (fun k ↦ γ (rSeq k)) Filter.atTop (nhds (γ t₀)) :=
      (γ.continuous.tendsto t₀).comp hr_tend
    have hnorm_atTop :
        Filter.Tendsto
          (fun k ↦ ‖(ψ ⟨γ (rSeq k), hU₀_sub_W (hr_U₀ k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
          Filter.atTop Filter.atTop :=
      hblow (fun k ↦ γ (rSeq k)) (fun k ↦ hU₀_sub_W (hr_U₀ k)) (γ t₀) ht₀_not_W hγ_tend
    have hξ_cont : Continuous ξ := proposition_aqaq hn hV hξ
    have hγV_tend :
        Filter.Tendsto (fun k ↦ (⟨γ (rSeq k), hγV (rSeq k)⟩ : V))
          Filter.atTop (nhds ⟨γ t₀, hγV t₀⟩) := by
      rw [tendsto_subtype_rng]
      exact hγ_tend
    have hnorm_nhds :
        Filter.Tendsto
          (fun k ↦ ‖(ξ ⟨γ (rSeq k), hγV (rSeq k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
          Filter.atTop (nhds ‖(ξ ⟨γ t₀, hγV t₀⟩ : Matrix (Fin n) (Fin n) ℝ)‖) :=
      ((continuous_norm.comp continuous_subtype_val).comp hξ_cont).continuousAt.tendsto.comp
        hγV_tend
    have hnorm_eq :
        (fun k ↦ ‖(ψ ⟨γ (rSeq k), hU₀_sub_W (hr_U₀ k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖) =
          fun k ↦ ‖(ξ ⟨γ (rSeq k), hγV (rSeq k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖ := by
      funext k
      have hk := congr_fun hU₀_eq ⟨γ (rSeq k), hr_U₀ k⟩
      exact congrArg (fun M : SymmetricMatrix n ↦ ‖(M : Matrix (Fin n) (Fin n) ℝ)‖) hk
    rw [hnorm_eq] at hnorm_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_nhds hnorm_atTop
  refine ⟨hVW, fun X ↦ ?_⟩
  let ψV : V → SymmetricMatrix n := fun Y ↦ ψ ⟨Y.1, hVW Y.2⟩
  have hψV_emb : IsOrderEmbeddingOn V ψV := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    exact isOrderEmbeddingOn_iff.mp hψ ⟨Y₁.1, hVW Y₁.2⟩ ⟨Y₂.1, hVW Y₂.2⟩
  have hagree_B : ∀ Y : V, Y.1 ∈ B → ξ Y = ψV Y := fun Y hYB ↦
    (hagree Y.1 (hVW Y.2) Y.2 hYB).symm
  exact congr_fun (theorem_mmjm hn hV hB_open hB_conn.nonempty hBV hξ hψV_emb hagree_B) X

end CoreExtensionLemma

section MainTheoremAndCorollaries

private lemma theorem_main_normalized {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    (hIcc : Set.Icc (0 : SymmetricMatrix n) 1 ⊆ U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ)
    (hφ0 : φ ⟨0, hIcc zero_mem_Icc_zero_one⟩ = 0)
    (hφ1 : φ ⟨1, hIcc one_mem_Icc_zero_one⟩ = 1) :
    ∃ (A : SymmetricMatrix n) (T : Matrix (Fin n) (Fin n) ℝ),
      IsUnit T ∧ U ⊆ domainU A ∧
      ∀ X : U, (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A X.1 := by
  have hφ_cont : Continuous φ := proposition_aqaq hn hU hφ
  let φ_Icc : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
    fun X ↦ φ ⟨X.1, hIcc X.2⟩
  have hφ_Icc_emb : IsOrderEmbeddingOn (Set.Icc 0 1) φ_Icc := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    exact isOrderEmbeddingOn_iff.mp hφ ⟨X.1, hIcc X.2⟩ ⟨Y.1, hIcc Y.2⟩
  have hincl_cont : Continuous (fun X : Set.Icc (0 : SymmetricMatrix n) 1 ↦
      (⟨X.1, hIcc X.2⟩ : U)) := Continuous.subtype_mk continuous_subtype_val _
  have hφ_Icc_cont : Continuous φ_Icc := hφ_cont.comp hincl_cont
  obtain ⟨T, hT⟩ := corollary_crev hn hφ_Icc_emb hφ0 hφ1
    hφ_Icc_cont.continuousAt hφ_Icc_cont.continuousAt
  let Tmat : Matrix (Fin n) (Fin n) ℝ := T
  let A : SymmetricMatrix n := symmOf (Tmatᵀ * Tmat - 1) (isHermitian_transpose_mul_sub_one Tmat)
  let B : Set (SymmetricMatrix n) := OpenMatrixInterval (0 : SymmetricMatrix n) 1
  have hB_open : IsOpen B := isOpen_openMatrixInterval 0 1
  have hB_conn : IsConnected B :=
    ⟨⟨(1 / 2 : ℝ) • 1, half_one_mem_openMatrixInterval_main⟩,
      (convex_openMatrixInterval 0 1).isPreconnected⟩
  have hBU : B ⊆ U := (openMatrixInterval_subset_Icc 0 1).trans hIcc
  have hBA : B ⊆ domainU A :=
    (openMatrixInterval_subset_Icc 0 1).trans (Icc_zero_one_subset_domainU_gramSub T.isUnit)
  let ψ : domainU A → SymmetricMatrix n := mobiusSymmDomainU Tmat A
  have hψ_emb : IsOrderEmbeddingOn (domainU A) ψ :=
    mobiusSymmDomainU_isOrderEmbedding T.isUnit A
  have hagree : ∀ (X : SymmetricMatrix n) (hXA : X ∈ domainU A) (hXU : X ∈ U),
      X ∈ B → ψ ⟨X, hXA⟩ = φ ⟨X, hXU⟩ := fun X hXA hXU hXB ↦ by
    have hXIcc : X ∈ Set.Icc (0 : SymmetricMatrix n) 1 := openMatrixInterval_subset_Icc 0 1 hXB
    apply ext_symm
    have hcrev := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ))
      (hT ⟨X, hXIcc⟩)
    simp only [φ_Icc, coe_phiGLSymm, phiGLMat_def] at hcrev
    rw [coe_mobiusSymmDomainU]
    exact hcrev.symm
  have hblow : ∀ (Xseq : ℕ → SymmetricMatrix n) (hXseq : ∀ k : ℕ, Xseq k ∈ domainU A)
      (X : SymmetricMatrix n), X ∉ domainU A → Filter.Tendsto Xseq Filter.atTop (nhds X) →
      Filter.Tendsto (fun k ↦ ‖(ψ ⟨Xseq k, hXseq k⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := fun Xseq hXseq X hX htend ↦ by
    simp_rw [ψ, coe_mobiusSymmDomainU]
    exact tendsto_norm_mobiusMat_atTop_of_domainU T.isUnit A hXseq hX htend
  obtain ⟨hUA, hφ_eq⟩ := extension_subset_and_eq_of_blowup hn
    (isMatrixDomain_domainU A) hU hB_open hB_conn hBA hBU hψ_emb hφ hagree hblow
  refine ⟨A, Tmat, T.isUnit, hUA, fun X ↦ ?_⟩
  have h1 := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ)) (hφ_eq X)
  simpa only [ψ, coe_mobiusSymmDomainU] using h1

private lemma theorem_main_of_Icc {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    (hIcc : Set.Icc (0 : SymmetricMatrix n) 1 ⊆ U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ)
    (hφ0 : φ ⟨0, hIcc zero_mem_Icc_zero_one⟩ = 0) :
    ∃ (A : SymmetricMatrix n) (T : Matrix (Fin n) (Fin n) ℝ),
      IsUnit T ∧ U ⊆ domainU A ∧
      ∀ X : U, (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A X.1 := by
  let S : SymmetricMatrix n := φ ⟨1, hIcc one_mem_Icc_zero_one⟩
  have hS : StrictlyLoewnerLT 0 S := by
    let φ_Icc : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n :=
      fun X ↦ φ ⟨X.1, hIcc X.2⟩
    have hφ_Icc_emb : IsOrderEmbeddingOn (Set.Icc 0 1) φ_Icc := by
      rw [isOrderEmbeddingOn_iff]; intro X Y
      exact isOrderEmbeddingOn_iff.mp hφ ⟨X.1, hIcc X.2⟩ ⟨Y.1, hIcc Y.2⟩
    have hcont : Continuous φ_Icc :=
      (proposition_aqaq hn hU hφ).comp (Continuous.subtype_mk continuous_subtype_val _)
    exact strictlyLoewnerLT_zero_of_orderEmbedding_Icc (X := ⟨1, one_mem_Icc_zero_one⟩)
      hφ_Icc_emb hφ0 hcont.continuousAt strictlyLoewnerLT_zero_one
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)
  have hC_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hS
  have hCinv_unit : IsUnit C⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hC_unit
  let ξ : U → SymmetricMatrix n := fun X ↦ symmConj C⁻¹ (φ X)
  have hξ_emb : IsOrderEmbeddingOn U ξ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [ξ]
    exact (isOrderEmbeddingOn_iff.mp hφ X Y).trans
      (symmConj_le_iff_of_isUnit hCinv_unit _ _).symm
  have hξ0 : ξ ⟨0, hIcc zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [ξ]; rw [hφ0, symmConj_zero]
  have hξ1 : ξ ⟨1, hIcc one_mem_Icc_zero_one⟩ = 1 := symmConj_inv_cfcSqrt hS
  obtain ⟨A, T₁, hT₁, hUA, hξ_eq⟩ := theorem_main_normalized hn hU hIcc hξ_emb hξ0 hξ1
  refine ⟨A, C * T₁, hC_unit.mul hT₁, hUA, fun X ↦ ?_⟩
  have hφX : φ X = symmConj C (ξ X) := by dsimp only [ξ]; rw [symmConj_self_inv hC_unit]
  calc ((φ X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ)
    _ = C * ((ξ X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) * Cᵀ := by
        rw [hφX, coe_symmConj]
    _ = C * mobiusMat T₁ A X.1 * Cᵀ := by rw [hξ_eq X]
    _ = mobiusMat (C * T₁) A X.1 := symmConj_mobiusMat C T₁ A X.1

private lemma norm_le_one_of_mem_Icc_zero_one {n : ℕ} {X : SymmetricMatrix n}
    (hX : X ∈ Set.Icc (0 : SymmetricMatrix n) 1) :
    ‖(X : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  have hlo : (0 : SymmetricMatrix n) - (1 : ℝ) • (1 : SymmetricMatrix n) ≤ X := by
    have hneg : (0 : SymmetricMatrix n) - (1 : ℝ) • (1 : SymmetricMatrix n) ≤ 0 := by
      have hmat : ((0 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
          (((0 : SymmetricMatrix n) - (1 : ℝ) • (1 : SymmetricMatrix n) : SymmetricMatrix n) :
            Matrix (Fin n) (Fin n) ℝ) = 1 := by
        ext i j; simp
      rw [symm_le_iff, hmat]
      exact Matrix.PosDef.one.posSemidef
    exact hneg.trans hX.1
  have hhi : X ≤ (0 : SymmetricMatrix n) + (1 : ℝ) • (1 : SymmetricMatrix n) := by
    simpa only [zero_add, one_smul] using hX.2
  have h := (norm_sub_le_iff_Icc_smul_one zero_le_one).mpr ⟨hlo, hhi⟩
  simpa only [coe_zero_symm, sub_zero] using h

/-- **Theorem `main`** (`\ref{main}`, `\ref{form}`): Let `n ≥ 2`, `U ⊆ S_n` be a matrix domain
with `0 ∈ U`, and `φ : U → S_n` be an order embedding satisfying `φ(0) = 0`. Then there exist
`A ∈ S_n` and an invertible real `n × n` matrix `T` such that `U ⊆ U_A` and
`φ(X) = T (X A + I)⁻¹ X Tᵀ` for every `X ∈ U`. -/
theorem theorem_main {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U) (h0U : (0 : SymmetricMatrix n) ∈ U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ)
    (hφ0 : φ ⟨0, h0U⟩ = 0) :
    ∃ (A : SymmetricMatrix n) (T : Matrix (Fin n) (Fin n) ℝ),
      IsUnit T ∧ U ⊆ domainU A ∧
      ∀ X : U, (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A X.1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU.isOpen 0 h0U
  obtain ⟨m, hm_gt⟩ := exists_nat_one_div_lt hε
  let m' : ℕ := m + 1
  have hm_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  let U' : Set (SymmetricMatrix n) := {X : SymmetricMatrix n | (m' : ℝ)⁻¹ • X ∈ U}
  have hU' : IsMatrixDomain U' := isMatrixDomain_preimage_smul hU (inv_pos.mpr hm_pos)
  have hIcc_U' : Set.Icc (0 : SymmetricMatrix n) 1 ⊆ U' := fun X hX ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, coe_zero_symm, sub_zero, coe_smul_symm,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (m' : ℝ)⁻¹ * ‖(X : Matrix (Fin n) (Fin n) ℝ)‖
      _ ≤ (m' : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_le_one_of_mem_Icc_zero_one hX)
            (inv_nonneg.mpr hm_pos.le)
      _ = 1 / ((m : ℝ) + 1) := by dsimp only [m']; push_cast; rw [one_div, mul_one]
      _ < ε := hm_gt
  let φ' : U' → SymmetricMatrix n := fun X ↦ φ ⟨(m' : ℝ)⁻¹ • X.1, X.2⟩
  have hφ'_emb : IsOrderEmbeddingOn U' φ' := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [φ']
    rw [← isOrderEmbeddingOn_iff.mp hφ]
    change X.1 ≤ Y.1 ↔ (m' : ℝ)⁻¹ • X.1 ≤ (m' : ℝ)⁻¹ • Y.1
    exact (smul_le_smul_iff_pos_symm (inv_pos.mpr hm_pos)).symm
  have hφ'0 : φ' ⟨0, hIcc_U' zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [φ']
    have heq : (⟨(m' : ℝ)⁻¹ • (0 : SymmetricMatrix n), hIcc_U' zero_mem_Icc_zero_one⟩ : U) =
        ⟨0, h0U⟩ := Subtype.ext (smul_zero _)
    rw [heq, hφ0]
  obtain ⟨A₁, T₁, hT₁, hU'_A₁, hφ'_eq⟩ := theorem_main_of_Icc hn hU' hIcc_U' hφ'_emb hφ'0
  let A : SymmetricMatrix n := (m' : ℝ) • A₁
  let T : Matrix (Fin n) (Fin n) ℝ := Real.sqrt (m' : ℝ) • T₁
  have hT_unit : IsUnit T := isUnit_smul_of_ne_zero (Real.sqrt_pos.mpr hm_pos).ne' hT₁
  refine ⟨A, T, hT_unit, fun X hXU ↦ ?_, fun X ↦ ?_⟩
  · have hmX_U' : (m' : ℝ) • X ∈ U' := by
      simp only [U', Set.mem_ofPred_eq, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
      exact hXU
    exact (smul_mem_domainU_iff hm_pos).mp (hU'_A₁ hmX_U')
  · have hmX_U' : (m' : ℝ) • X.1 ∈ U' := by
      simp only [U', Set.mem_ofPred_eq, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
      exact X.2
    have hX_sub : (⟨(m' : ℝ)⁻¹ • ((m' : ℝ) • X.1), hmX_U'⟩ : U) = X := by
      apply Subtype.ext
      change (m' : ℝ)⁻¹ • ((m' : ℝ) • X.1) = X.1
      rw [smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    have hφX := hφ'_eq ⟨(m' : ℝ) • X.1, hmX_U'⟩
    have hφ_eq_φ' : φ X = φ' ⟨(m' : ℝ) • X.1, hmX_U'⟩ := congrArg φ hX_sub.symm
    rw [hφ_eq_φ', hφX, coe_smul_symm]
    exact mobiusMat_smul hm_pos.le T₁ A₁ X.1

private lemma exists_mobius_domain_extension {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ) :
    ∃ (W : Set (SymmetricMatrix n)) (A : SymmetricMatrix n) (T : Matrix (Fin n) (Fin n) ℝ)
      (C K : SymmetricMatrix n),
      IsUnit T ∧
      W = {Y : SymmetricMatrix n | Y - C ∈ domainU A} ∧
      IsMatrixDomain W ∧
      U ⊆ W ∧
      (∀ X : U, (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A (X.1 - C) + K) ∧
      (∀ (V : Set (SymmetricMatrix n)) (ξ : V → SymmetricMatrix n),
        IsMatrixDomain V → IsOrderEmbeddingOn V ξ → U ⊆ V →
        (∀ (X : SymmetricMatrix n) (hXU : X ∈ U) (hXV : X ∈ V), ξ ⟨X, hXV⟩ = φ ⟨X, hXU⟩) →
        V ⊆ W ∧ ∀ Y : V,
          (ξ Y : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A (Y.1 - C) + K) := by
  obtain ⟨C, hCU⟩ := hU.nonempty
  let K : SymmetricMatrix n := φ ⟨C, hCU⟩
  let U₀ : Set (SymmetricMatrix n) := {X : SymmetricMatrix n | X + C ∈ U}
  have hU₀ : IsMatrixDomain U₀ := isMatrixDomain_translate hU C
  have h0U₀ : (0 : SymmetricMatrix n) ∈ U₀ := by simpa [U₀] using hCU
  let φ₀ : U₀ → SymmetricMatrix n := fun X ↦ φ ⟨X.1 + C, X.2⟩ - K
  have hφ₀_emb : IsOrderEmbeddingOn U₀ φ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [φ₀]
    rw [sub_le_sub_iff_right, ← isOrderEmbeddingOn_iff.mp hφ]
    change X.1 ≤ Y.1 ↔ X.1 + C ≤ Y.1 + C
    exact (add_le_add_iff_right C).symm
  have hφ₀0 : φ₀ ⟨0, h0U₀⟩ = 0 := by
    dsimp only [φ₀, K]
    have heq : (⟨(0 : SymmetricMatrix n) + C, h0U₀⟩ : U) = ⟨C, hCU⟩ := Subtype.ext (zero_add C)
    rw [heq, sub_self]
  obtain ⟨A, T, hT, hU₀A, hφ₀_eq⟩ := theorem_main hn hU₀ h0U₀ hφ₀_emb hφ₀0
  let W : Set (SymmetricMatrix n) := {Y : SymmetricMatrix n | Y - C ∈ domainU A}
  have hW_eq : W = {Y : SymmetricMatrix n | Y + (-C) ∈ domainU A} := by
    ext Y; simp [W, sub_eq_add_neg]
  have hW : IsMatrixDomain W := by
    rw [hW_eq]
    exact isMatrixDomain_translate (isMatrixDomain_domainU A) (-C)
  have hUW : U ⊆ W := fun X hXU ↦ by
    change X - C ∈ domainU A
    exact hU₀A (by simp [U₀, sub_add_cancel, hXU])
  let ψ : W → SymmetricMatrix n := fun Y ↦ mobiusSymmDomainU T A ⟨Y.1 - C, Y.2⟩ + K
  have hψ_coe : ∀ Y : W, (ψ Y : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A (Y.1 - C) + K :=
    fun Y ↦ by rw [coe_add_symm, coe_mobiusSymmDomainU, coe_sub_symm]
  have hψ_emb : IsOrderEmbeddingOn W ψ := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    dsimp only [ψ]
    rw [add_le_add_iff_right]
    have h1 := mobiusSymmDomainU_isOrderEmbedding hT A
    rw [isOrderEmbeddingOn_iff] at h1
    have h2 := h1 ⟨Y₁.1 - C, Y₁.2⟩ ⟨Y₂.1 - C, Y₂.2⟩
    change Y₁.1 ≤ Y₂.1 ↔ mobiusSymmDomainU T A ⟨Y₁.1 - C, Y₁.2⟩ ≤
      mobiusSymmDomainU T A ⟨Y₂.1 - C, Y₂.2⟩
    rw [← h2]
    change Y₁.1 ≤ Y₂.1 ↔ Y₁.1 - C ≤ Y₂.1 - C
    exact (sub_le_sub_iff_right C).symm
  have hφ_eq : ∀ X : U, (φ X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A (X.1 - C) + K :=
    fun X ↦ by
      have hX_U₀ : X.1 - C ∈ U₀ := by simp [U₀, sub_add_cancel, X.2]
      have h1 := hφ₀_eq ⟨X.1 - C, hX_U₀⟩
      have hsub : (⟨(X.1 - C) + C, hX_U₀⟩ : U) = X := Subtype.ext (sub_add_cancel X.1 C)
      dsimp only [φ₀] at h1
      rw [hsub, coe_sub_symm, coe_sub_symm] at h1
      have h2 := eq_add_of_sub_eq h1
      simpa only [coe_add_symm] using h2
  refine ⟨W, A, T, C, K, hT, rfl, hW, hUW, hφ_eq, ?_⟩
  intro V ξ hV hξ hUV hξ_agree
  have hagree_U : ∀ (X : SymmetricMatrix n) (hXW : X ∈ W) (hXV : X ∈ V),
      X ∈ U → ψ ⟨X, hXW⟩ = ξ ⟨X, hXV⟩ := fun X hXW hXV hXU ↦ by
    rw [hξ_agree X hXU hXV]
    apply ext_symm
    rw [hψ_coe, hφ_eq ⟨X, hXU⟩]
  have hblow : ∀ (Xseq : ℕ → SymmetricMatrix n) (hXseq : ∀ k : ℕ, Xseq k ∈ W)
      (X : SymmetricMatrix n), X ∉ W → Filter.Tendsto Xseq Filter.atTop (nhds X) →
      Filter.Tendsto (fun k ↦ ‖(ψ ⟨Xseq k, hXseq k⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := fun Xseq hXseq X hX htend ↦ by
    let Yseq : ℕ → SymmetricMatrix n := fun k ↦ Xseq k - C
    have hY_U : ∀ k : ℕ, Yseq k ∈ domainU A := fun k ↦ hXseq k
    have hY_not : X - C ∉ domainU A := hX
    have hY_tend : Filter.Tendsto Yseq Filter.atTop (nhds (X - C)) := htend.sub tendsto_const_nhds
    have hmob : Filter.Tendsto
        (fun k ↦ ‖(mobiusSymmDomainU T A ⟨Yseq k, hY_U k⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := by
      simp_rw [coe_mobiusSymmDomainU]
      exact tendsto_norm_mobiusMat_atTop_of_domainU hT A hY_U hY_not hY_tend
    exact norm_atTop_add_const hmob K
  obtain ⟨hVW, hξ_eq⟩ := extension_subset_and_eq_of_blowup hn hW hV hU.isOpen hU.isConnected
    hUW hUV hψ_emb hξ hagree_U hblow
  refine ⟨hVW, fun Y ↦ ?_⟩
  have h1 := congr_arg (fun M : SymmetricMatrix n ↦ (M : Matrix (Fin n) (Fin n) ℝ)) (hξ_eq Y)
  exact h1.trans (hψ_coe ⟨Y.1, hVW Y.2⟩)

/-- **Corollary `konzul`** (`\ref{konzul}`): If `n ≥ 2`, `U ⊆ S_n` is a matrix domain, and
`φ : U → S_n` is an order embedding, then `Set.range φ` is a matrix domain and `φ : U → Set.range φ`
is a homeomorphism and order isomorphism. -/
theorem corollary_konzul {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ) :
    IsMatrixDomain (Set.range φ) ∧
      (∃ e : U ≃ₜ Set.range φ, ∀ X : U, (e X : SymmetricMatrix n) = φ X) ∧
      IsOrderIsoOn U (Set.range φ) (fun X ↦ ⟨φ X, X, rfl⟩) := by
  obtain ⟨C, hCU⟩ := hU.nonempty
  let K : SymmetricMatrix n := φ ⟨C, hCU⟩
  let U₀ : Set (SymmetricMatrix n) := {X : SymmetricMatrix n | X + C ∈ U}
  have hU₀ : IsMatrixDomain U₀ := isMatrixDomain_translate hU C
  have h0U₀ : (0 : SymmetricMatrix n) ∈ U₀ := by simpa [U₀] using hCU
  let φ₀ : U₀ → SymmetricMatrix n := fun X ↦ φ ⟨X.1 + C, X.2⟩ - K
  have hφ₀_emb : IsOrderEmbeddingOn U₀ φ₀ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [φ₀]
    rw [sub_le_sub_iff_right, ← isOrderEmbeddingOn_iff.mp hφ]
    change X.1 ≤ Y.1 ↔ X.1 + C ≤ Y.1 + C
    exact (add_le_add_iff_right C).symm
  have hφ₀0 : φ₀ ⟨0, h0U₀⟩ = 0 := by
    dsimp only [φ₀, K]
    have heq : (⟨(0 : SymmetricMatrix n) + C, h0U₀⟩ : U) = ⟨C, hCU⟩ := Subtype.ext (zero_add C)
    rw [heq, sub_self]
  obtain ⟨A, T, hT, hU₀A, hφ₀_eq⟩ := theorem_main hn hU₀ h0U₀ hφ₀_emb hφ₀0
  have hφ_cont : Continuous φ := proposition_aqaq hn hU hφ
  have hconn : IsConnected (Set.range φ) := by
    have _ : ConnectedSpace U := Subtype.connectedSpace hU.isConnected
    exact isConnected_range hφ_cont
  have hU₀_open_dom : IsOpen {X : domainU A | X.1 ∈ U₀} :=
    hU₀.isOpen.preimage continuous_subtype_val
  let psiH := psiSymmHomeomorphDomainU A
  have himg_open_neg : IsOpen (psiH '' {X : domainU A | X.1 ∈ U₀}) :=
    psiH.isOpenMap _ hU₀_open_dom
  have hdomNeg_open : IsOpen (domainU (-A)) := isOpen_domainU (-A)
  let V₁ : Set (SymmetricMatrix n) :=
    {Z : SymmetricMatrix n | ∃ hZ : Z ∈ domainU (-A),
      (⟨Z, hZ⟩ : domainU (-A)) ∈ psiH '' {X : domainU A | X.1 ∈ U₀}}
  have hV₁_open : IsOpen V₁ := by
    obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp himg_open_neg
    have hV₁_eq : V₁ = domainU (-A) ∩ W₀ := by
      ext Z; refine ⟨fun ⟨hZ, hmem⟩ ↦ ⟨hZ, ?_⟩, fun ⟨hZ, hW⟩ ↦ ⟨hZ, ?_⟩⟩
      · exact (Set.ext_iff.mp hW₀_eq ⟨Z, hZ⟩).mpr hmem
      · exact (Set.ext_iff.mp hW₀_eq ⟨Z, hZ⟩).mp hW
    rw [hV₁_eq]
    exact hdomNeg_open.inter hW₀_open
  have hTinv : IsUnit T⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hT
  let gInv : SymmetricMatrix n → SymmetricMatrix n := fun Y ↦ symmConj T⁻¹ (Y - K)
  have hgInv_cont : Continuous gInv :=
    (continuous_symmConj T⁻¹).comp (continuous_id.sub continuous_const)
  have hφ_psi_eq : ∀ (Z : domainU A) (hZU₀ : Z.1 ∈ U₀),
      φ ⟨Z.1 + C, hZU₀⟩ = symmConj T (psiSymmDomainU A Z) + K := fun Z hZU₀ ↦ by
    apply ext_symm
    have h1 := hφ₀_eq ⟨Z.1, hZU₀⟩
    dsimp only [φ₀] at h1
    rw [coe_sub_symm] at h1
    have h2 := eq_add_of_sub_eq h1
    rw [coe_add_symm, coe_symmConj, coe_psiSymmDomainU, coe_psiSymm, psiMat_def]
    dsimp only
    rw [← Matrix.mul_assoc]
    simpa only [mobiusMat_def] using h2
  have hrange_eq : Set.range φ = gInv ⁻¹' V₁ := by
    ext Y
    refine ⟨?_, ?_⟩
    · rintro ⟨X, rfl⟩
      have hXU₀ : X.1 - C ∈ U₀ := by simp [U₀, sub_add_cancel, X.2]
      have hXA : X.1 - C ∈ domainU A := hU₀A hXU₀
      have hsub : (⟨(X.1 - C) + C, hXU₀⟩ : U) = X := Subtype.ext (sub_add_cancel X.1 C)
      have hφX_eq : φ X = symmConj T (psiSymmDomainU A ⟨X.1 - C, hXA⟩) + K :=
        (congrArg φ hsub).symm.trans (hφ_psi_eq ⟨X.1 - C, hXA⟩ hXU₀)
      have hgInv_eq : gInv (φ X) = (psiSymmDomainU A ⟨X.1 - C, hXA⟩ : SymmetricMatrix n) := by
        dsimp only [gInv]; rw [hφX_eq, add_sub_cancel_right, symmConj_inv_self hT]
      have hmemNeg : gInv (φ X) ∈ domainU (-A) := by
        rw [hgInv_eq]; exact (psiSymmDomainU A ⟨X.1 - C, hXA⟩).2
      refine ⟨hmemNeg, ⟨⟨X.1 - C, hXA⟩, hXU₀, Subtype.ext ?_⟩⟩
      simpa only [psiH, psiSymmHomeomorphDomainU_apply] using hgInv_eq.symm
    · rintro ⟨hmemNeg, ⟨Z, hZU₀, hZeq⟩⟩
      refine ⟨⟨Z.1 + C, hZU₀⟩, ?_⟩
      have hZ_eq : (psiSymmDomainU A Z : SymmetricMatrix n) = gInv Y := by
        simpa only [psiH, psiSymmHomeomorphDomainU_apply] using congrArg Subtype.val hZeq
      have hY_eq : Y = symmConj T (psiSymmDomainU A Z) + K := by
        have h2 := congrArg (symmConj T) hZ_eq
        dsimp only [gInv] at h2
        rw [symmConj_self_inv hT] at h2
        exact eq_add_of_sub_eq h2.symm
      rw [hφ_psi_eq Z hZU₀, ← hY_eq]
  have hopen : IsOpen (Set.range φ) := by
    rw [hrange_eq]
    exact hV₁_open.preimage hgInv_cont
  have hbij : Function.Bijective (fun X : U ↦ (⟨φ X, X, rfl⟩ : Set.range φ)) :=
    ⟨fun X Y hXY ↦ hφ.injective (congrArg Subtype.val hXY),
      fun ⟨_, X, rfl⟩ ↦ ⟨X, rfl⟩⟩
  let invFun : Set.range φ → U := fun Y ↦
    let Z : domainU (-A) := ⟨gInv Y.1, ((Set.ext_iff.mp hrange_eq Y.1).mp Y.2).1⟩
    let W₀ : domainU A := psiH.symm Z
    ⟨W₀.1 + C, by
      obtain ⟨hneg, ⟨X₀, hX₀, hX₀eq⟩⟩ := (Set.ext_iff.mp hrange_eq Y.1).mp Y.2
      have hZeq : Z = psiH X₀ := Subtype.ext (congrArg Subtype.val hX₀eq.symm)
      have hW₀eq : W₀ = X₀ := by dsimp only [W₀]; rw [hZeq, psiH.symm_apply_apply]
      rwa [hW₀eq]⟩
  have hinv_cont : Continuous invFun := by
    have hZ_cont : Continuous (fun Y : Set.range φ ↦
        (⟨gInv Y.1, ((Set.ext_iff.mp hrange_eq Y.1).mp Y.2).1⟩ : domainU (-A))) :=
      Continuous.subtype_mk (hgInv_cont.comp continuous_subtype_val) _
    exact Continuous.subtype_mk
      ((continuous_subtype_val.comp (psiH.symm.continuous.comp hZ_cont)).add continuous_const) _
  let e : U ≃ₜ Set.range φ :=
    { toFun := fun X ↦ ⟨φ X, X, rfl⟩
      invFun := invFun
      left_inv := fun X ↦ by
        apply hφ.injective
        let Y : Set.range φ := ⟨φ X, X, rfl⟩
        let Z : domainU (-A) := ⟨gInv Y.1, ((Set.ext_iff.mp hrange_eq Y.1).mp Y.2).1⟩
        let W₀ : domainU A := psiH.symm Z
        have hW₀_U₀ : W₀.1 ∈ U₀ := (invFun Y).2
        have hsub : (⟨W₀.1 + C, hW₀_U₀⟩ : U) = invFun Y := rfl
        have hφ_inv : φ (invFun Y) = symmConj T (psiSymmDomainU A W₀) + K :=
          (congrArg φ hsub).symm.trans (hφ_psi_eq W₀ hW₀_U₀)
        have hpsi_eq : (psiSymmDomainU A W₀ : SymmetricMatrix n) = gInv Y.1 := by
          have h := congrArg Subtype.val (psiH.apply_symm_apply Z)
          simpa only [psiH, psiSymmHomeomorphDomainU_apply, Z, W₀] using h
        change φ (invFun Y) = Y.1
        rw [hφ_inv, hpsi_eq]
        dsimp only [gInv]
        rw [symmConj_self_inv hT, sub_add_cancel]
      right_inv := fun Y ↦ by
        apply Subtype.ext
        let Z : domainU (-A) := ⟨gInv Y.1, ((Set.ext_iff.mp hrange_eq Y.1).mp Y.2).1⟩
        let W₀ : domainU A := psiH.symm Z
        have hW₀_U₀ : W₀.1 ∈ U₀ := (invFun Y).2
        have hsub : (⟨W₀.1 + C, hW₀_U₀⟩ : U) = invFun Y := rfl
        have hφ_inv : φ (invFun Y) = symmConj T (psiSymmDomainU A W₀) + K :=
          (congrArg φ hsub).symm.trans (hφ_psi_eq W₀ hW₀_U₀)
        have hpsi_eq : (psiSymmDomainU A W₀ : SymmetricMatrix n) = gInv Y.1 := by
          have h := congrArg Subtype.val (psiH.apply_symm_apply Z)
          simpa only [psiH, psiSymmHomeomorphDomainU_apply, Z, W₀] using h
        change φ (invFun Y) = Y.1
        rw [hφ_inv, hpsi_eq]
        dsimp only [gInv]
        rw [symmConj_self_inv hT, sub_add_cancel]
      continuous_toFun := Continuous.subtype_mk hφ_cont _
      continuous_invFun := hinv_cont }
  refine ⟨⟨hopen, hconn⟩, ⟨e, fun _ ↦ rfl⟩, hbij, fun X Y ↦ ?_⟩
  exact isOrderEmbeddingOn_iff.mp hφ X Y

/-- Predicate expressing that `(U₂, φ₂)` extends `(U₁, φ₁)` as an order embedding between matrix
domains (`orderembedreal.tex`, lines 1067–1068). -/
def IsOrderEmbeddingExtension {n : ℕ} {U₁ U₂ : Set (SymmetricMatrix n)}
    (φ₁ : U₁ → SymmetricMatrix n) (φ₂ : U₂ → SymmetricMatrix n) : Prop :=
  IsMatrixDomain U₁ ∧ IsMatrixDomain U₂ ∧
    IsOrderEmbeddingOn U₁ φ₁ ∧ IsOrderEmbeddingOn U₂ φ₂ ∧
    U₁ ⊆ U₂ ∧ ∀ (X : SymmetricMatrix n) (h₁ : X ∈ U₁) (h₂ : X ∈ U₂), φ₂ ⟨X, h₂⟩ = φ₁ ⟨X, h₁⟩

/-- Predicate expressing that an order embedding `φ : U → S_n` on a matrix domain is maximal,
i.e., admits no proper order-embedding extension (`orderembedreal.tex`, lines 1067–1068). -/
def IsMaximalOrderEmbedding {n : ℕ} {U : Set (SymmetricMatrix n)}
    (φ : U → SymmetricMatrix n) : Prop :=
  IsMatrixDomain U ∧ IsOrderEmbeddingOn U φ ∧
    ∀ (V : Set (SymmetricMatrix n)) (ψ : V → SymmetricMatrix n),
      IsOrderEmbeddingExtension φ ψ → V = U

/-- **Corollary `glavposl`** (`\ref{glavposl}`): Let `n ≥ 2`, `U ⊆ S_n` be a matrix domain, and
`φ : U → S_n` be an order embedding. Then `φ` admits a unique maximal extension `ψ : W → S_n`,
and if `W ≠ S_n`, then `‖ψ(X_k)‖ → ∞` for every sequence `(X_k) ⊂ W` converging to `X ∉ W`. -/
theorem corollary_glavposl {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {φ : U → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn U φ) :
    ∃ (W : Set (SymmetricMatrix n)) (ψ : W → SymmetricMatrix n),
      IsOrderEmbeddingExtension φ ψ ∧ IsMaximalOrderEmbedding ψ ∧
      (W ≠ Set.univ → ∀ (Xseq : ℕ → SymmetricMatrix n) (hW : ∀ k : ℕ, Xseq k ∈ W)
        (X : SymmetricMatrix n), X ∉ W → Filter.Tendsto Xseq Filter.atTop (nhds X) →
        Filter.Tendsto (fun k ↦ ‖ψ ⟨Xseq k, hW k⟩‖) Filter.atTop Filter.atTop) ∧
      (∀ (W' : Set (SymmetricMatrix n)) (ψ' : W' → SymmetricMatrix n),
        IsOrderEmbeddingExtension φ ψ' → IsMaximalOrderEmbedding ψ' →
        W' = W ∧ ∀ (Y : SymmetricMatrix n) (h' : Y ∈ W') (h : Y ∈ W),
          ψ' ⟨Y, h'⟩ = ψ ⟨Y, h⟩) := by
  obtain ⟨W, A, T, C, K, hT, hW_eq, hW, hUW, hφ_eq, hmax_prop⟩ :=
    exists_mobius_domain_extension hn hU hφ
  have hmemW_iff : ∀ Y : SymmetricMatrix n, Y ∈ W ↔ Y - C ∈ domainU A := fun Y ↦ by
    rw [hW_eq]; rfl
  let ψ : W → SymmetricMatrix n := fun Y ↦
    mobiusSymmDomainU T A ⟨Y.1 - C, (hmemW_iff Y.1).mp Y.2⟩ + K
  have hψ_coe : ∀ Y : W, (ψ Y : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A (Y.1 - C) + K :=
    fun Y ↦ by rw [coe_add_symm, coe_mobiusSymmDomainU, coe_sub_symm]
  have hψ_emb : IsOrderEmbeddingOn W ψ := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    dsimp only [ψ]
    rw [add_le_add_iff_right]
    have h1 := mobiusSymmDomainU_isOrderEmbedding hT A
    rw [isOrderEmbeddingOn_iff] at h1
    have h2 := h1 ⟨Y₁.1 - C, (hmemW_iff Y₁.1).mp Y₁.2⟩
      ⟨Y₂.1 - C, (hmemW_iff Y₂.1).mp Y₂.2⟩
    change Y₁.1 ≤ Y₂.1 ↔ mobiusSymmDomainU T A ⟨Y₁.1 - C, (hmemW_iff Y₁.1).mp Y₁.2⟩ ≤
      mobiusSymmDomainU T A ⟨Y₂.1 - C, (hmemW_iff Y₂.1).mp Y₂.2⟩
    rw [← h2]
    change Y₁.1 ≤ Y₂.1 ↔ Y₁.1 - C ≤ Y₂.1 - C
    exact (sub_le_sub_iff_right C).symm
  have hφψ_ext : IsOrderEmbeddingExtension φ ψ :=
    ⟨hU, hW, hφ, hψ_emb, hUW, fun X hXU hXW ↦ by
      apply ext_symm; rw [hψ_coe, hφ_eq ⟨X, hXU⟩]⟩
  have hψ_max : IsMaximalOrderEmbedding ψ := by
    refine ⟨hW, hψ_emb, fun V ξ hξ_ext ↦ ?_⟩
    obtain ⟨_, hV, _, hξ_emb, hWV, hξψ⟩ := hξ_ext
    have hUV : U ⊆ V := hUW.trans hWV
    have hξφ : ∀ (X : SymmetricMatrix n) (hXU : X ∈ U) (hXV : X ∈ V),
        ξ ⟨X, hXV⟩ = φ ⟨X, hXU⟩ := fun X hXU hXV ↦ by
      rw [hξψ X (hUW hXU) hXV]
      apply ext_symm; rw [hψ_coe, hφ_eq ⟨X, hXU⟩]
    obtain ⟨hVW, _⟩ := hmax_prop V ξ hV hξ_emb hUV hξφ
    exact le_antisymm hVW hWV
  refine ⟨W, ψ, hφψ_ext, hψ_max, ?_, ?_⟩
  · intro _ Xseq hXseq X hX htend
    let Yseq : ℕ → SymmetricMatrix n := fun k ↦ Xseq k - C
    have hY_U : ∀ k : ℕ, Yseq k ∈ domainU A := fun k ↦ (hmemW_iff (Xseq k)).mp (hXseq k)
    have hY_not : X - C ∉ domainU A := fun hmem ↦ hX ((hmemW_iff X).mpr hmem)
    have hY_tend : Filter.Tendsto Yseq Filter.atTop (nhds (X - C)) := htend.sub tendsto_const_nhds
    have hmob : Filter.Tendsto
        (fun k ↦ ‖(mobiusSymmDomainU T A ⟨Yseq k, hY_U k⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := by
      simp_rw [coe_mobiusSymmDomainU]
      exact tendsto_norm_mobiusMat_atTop_of_domainU hT A hY_U hY_not hY_tend
    change Filter.Tendsto
      (fun k ↦ ‖((mobiusSymmDomainU T A ⟨Yseq k, hY_U k⟩ + K : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ)‖) Filter.atTop Filter.atTop
    exact norm_atTop_add_const hmob K
  · intro W' ψ' hφψ' hψ'_max
    obtain ⟨_, hW', _, hψ'_emb, hUW', hψ'φ⟩ := hφψ'
    obtain ⟨hW'W, hψ'_eq⟩ := hmax_prop W' ψ' hW' hψ'_emb hUW' hψ'φ
    have hψ'_to_ψ : IsOrderEmbeddingExtension ψ' ψ :=
      ⟨hW', hW, hψ'_emb, hψ_emb, hW'W, fun Y hY' hY ↦ by
        apply ext_symm
        rw [hψ_coe, hψ'_eq ⟨Y, hY'⟩]⟩
    have hWW' : W = W' := hψ'_max.2.2 W ψ hψ'_to_ψ
    refine ⟨hWW'.symm, fun Y hY' hY ↦ ?_⟩
    apply ext_symm
    rw [hψ'_eq ⟨Y, hY'⟩, hψ_coe]

end MainTheoremAndCorollaries

end Papers.arxiv_2606_20126
