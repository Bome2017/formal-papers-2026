module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06418.LieCornerIso

import Mathlib.Tactic.Ring

/-!
# Lie Isomorphisms of Triangular Matrix Algebras (`arXiv:2607.06418`, §3, Lemma 3 & Theorem 1)

Formalizes Lemma 3 and Theorem 1 of `arXiv:2607.06418`,
classifying all $\Phi$-Lie algebra isomorphisms
$\varphi : T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ[\Phi] T(S)^{(-)} / (\Phi \cdot I_S)$
for $n \ge 3$ and associative unital $\Phi$-algebras $R, S$: every such isomorphism lifts to
$\widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 - \widetilde{\psi}_2)$ for an idempotent
$h \in \Phi$, a corner algebra isomorphism $\psi_1 : hR \simeqₐ[\Phi] hS$, a corner algebra
anti-isomorphism $\psi_2 : (1 - h)R \simeqₐ[\Phi] ((1 - h)S)^{\mathrm{op}}$, and invertible
matrices $g_1 \in UT(n, S)$ and $g_2 \in \mathrm{Diag}(S^\times)$.

## Main declarations

- `Papers.arxiv_2607_06418.lemma3_corner_antiIso`: lifting of $\varphi$ on $fT(R)$ to
  $-\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}_2$.
- `Papers.arxiv_2607_06418.theorem1_lie_isomorphism`: main classification theorem for Lie
  isomorphisms of $T(R)^{(-)} / (\Phi \cdot I_R)$.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Theorem 1 (lines 258–272) and Lemma 3 / Theorem 1 proof (lines 1137–1513).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section Lemma3AndTheorem1

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

/-- Lemma 3: If $\varphi(e_{11}(f)) \equiv e_{nn}(-f) \pmod{\mathfrak{A}(S)}$,
then on $fT(R)$ the isomorphism $\varphi$ lifts to $-\widehat{g}_1 \widehat{g}_2 \widetilde{\psi}$
for a corner algebra anti-isomorphism $\psi : fR \simeqₐ[\Phi] (fS)^{\mathrm{op}}$ and
$g_1 \in UT(n, S)$, $g_2 \in \mathrm{Diag}(S^\times)$. -/
theorem lemma3_corner_antiIso (hn : 3 ≤ n) {f : Φ} (hf : IsIdempotentElem f)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S)
    {U : upperTriangularAlg Φ n S} (hU : U ∈ strictUpperIdeal Φ n S)
    (hφ0 : φ (mkLie (diagUnit ⟨0, by omega⟩ f)) = mkLie (diagUnit ⟨n - 1, by omega⟩ (-f) + U)) :
    ∃ (ψ : IdempotentCorner Φ R f hf ≃ₐ[Φ] (IdempotentCorner Φ S f hf)ᵐᵒᵖ)
      (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ),
      ∀ M : upperTriangularAlg Φ n R,
        φ (mkLie (f • M)) =
          mkLie (-conjUnitriangular g₁
            (conjDiagUnits g₂ (liftAntiCornerAlgHom ψ.toAlgHom M))) := by
  let π : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n Sᵐᵒᵖ := φ.trans antiTransposeLieEquiv
  let U' : upperTriangularAlg Φ n Sᵐᵒᵖ := -MulOpposite.unop (antiTranspose Φ n S U)
  have hU' : U' ∈ strictUpperIdeal Φ n Sᵐᵒᵖ := fun i ↦ by
    simp [U', hU i.rev]
  have hπ0 : π (mkLie (diagUnit ⟨0, by omega⟩ f)) = mkLie (diagUnit ⟨0, by omega⟩ f + U') := by
    simp only [π, LieEquiv.trans_apply, hφ0, antiTransposeLieEquiv_mkLie, U']
    congr 1
    rw [map_add, MulOpposite.unop_add, neg_add_rev, add_comm (-MulOpposite.unop _)]
    have hrevn : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    simp only [antiTranspose_diagUnit, hrevn, MulOpposite.unop_op]
    ext i j
    by_cases hij : i = ⟨0, by omega⟩ <;> simp [Matrix.single_apply, hij] <;> split_ifs <;> simp
  obtain ⟨χ, g₁', g₂', hχ⟩ := lemma2_corner_iso hn hf π hU' hπ0
  obtain ⟨g₁, hg₁⟩ := antiTranspose_conjUnitriangular (Φ := Φ) g₁'
  obtain ⟨g₂, hg₂⟩ := antiTranspose_conjDiagUnits (Φ := Φ) g₂'
  let ψ : IdempotentCorner Φ R f hf ≃ₐ[Φ] (IdempotentCorner Φ S f hf)ᵐᵒᵖ :=
    χ.trans (oppositeCornerEquiv Φ S f hf)
  refine ⟨ψ, g₁, g₂, fun M ↦ ?_⟩
  have h1 := congrArg (antiTransposeLieEquiv (Φ := Φ) (n := n) (S := S)).symm (hχ M)
  simp only [π, LieEquiv.trans_apply, LieEquiv.symm_apply_apply,
    antiTransposeLieEquiv_symm_mkLie] at h1
  rw [h1]
  congr 1
  have h_neg : ∀ X : upperTriangularAlg Φ n Sᵐᵒᵖ,
      (antiTranspose Φ n S).symm (MulOpposite.op (-X)) =
        -((antiTranspose Φ n S).symm (MulOpposite.op X)) := by
    intro X
    apply (antiTranspose Φ n S).injective
    apply MulOpposite.unop_injective
    simp
  rw [h_neg]
  congr 1
  have step1 : (antiTranspose Φ n S).symm (MulOpposite.op
      (conjUnitriangular g₁' (conjDiagUnits g₂' (liftCornerAlgHom χ.toAlgHom M)))) =
    conjUnitriangular g₁ ((antiTranspose Φ n S).symm (MulOpposite.op
      (conjDiagUnits g₂' (liftCornerAlgHom χ.toAlgHom M)))) := by
    conv_lhs =>
      rw [← MulOpposite.unop_op (conjDiagUnits g₂' (liftCornerAlgHom χ.toAlgHom M)),
        ← (antiTranspose Φ n S).apply_symm_apply
          (MulOpposite.op (conjDiagUnits g₂' (liftCornerAlgHom χ.toAlgHom M)))]
    exact hg₁ _
  have step2 : (antiTranspose Φ n S).symm (MulOpposite.op
      (conjDiagUnits g₂' (liftCornerAlgHom χ.toAlgHom M))) =
    conjDiagUnits g₂ ((antiTranspose Φ n S).symm (MulOpposite.op
      (liftCornerAlgHom χ.toAlgHom M))) := by
    conv_lhs =>
      rw [← MulOpposite.unop_op (liftCornerAlgHom χ.toAlgHom M),
        ← (antiTranspose Φ n S).apply_symm_apply
          (MulOpposite.op (liftCornerAlgHom χ.toAlgHom M))]
    exact hg₂ _
  rw [step1, step2, antiTranspose_liftCornerAlgHom]
  rfl

/-- Theorem 1: Let $n \ge 3$ and let $R, S$ be associative unital algebras over a
commutative ring $\Phi$ with $1$ (faithful over $\Phi$). Then every $\Phi$-Lie algebra isomorphism
$\varphi : T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ[\Phi] T(S)^{(-)} / (\Phi \cdot I_S)$ lifts to
$\widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 - \widetilde{\psi}_2)$ for an idempotent
$h \in \Phi$, a corner algebra isomorphism $\psi_1 : hR \simeqₐ[\Phi] hS$, a corner algebra
anti-isomorphism $\psi_2 : (1 - h)R \simeqₐ[\Phi] ((1 - h)S)^{\mathrm{op}}$, and invertible
matrices $g_1 \in UT(n, S)$ and $g_2 \in \mathrm{Diag}(S^\times)$. -/
theorem theorem1_lie_isomorphism [FaithfulSMul Φ R] [FaithfulSMul Φ S] (hn : 3 ≤ n)
    (φ : LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S) :
    ∃ (h : Φ) (hh : IsIdempotentElem h)
      (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
      (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
        (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
      (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ),
      ∀ M : upperTriangularAlg Φ n R,
        φ (mkLie M) =
          mkLie (conjUnitriangular g₁ (conjDiagUnits g₂
            (liftCornerAlgHom ψ₁.toAlgHom M - liftAntiCornerAlgHom ψ₂.toAlgHom M))) := by
  obtain ⟨h, hh, M₀, hmkM₀, hM₀_0, hM₀_mid, hM₀_n⟩ := lemma1_idempotent_diag hn φ
  let i₀ : Fin n := ⟨0, by omega⟩
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  have h0n : i₀ ≠ iₙ := by intro h; have := congrArg Fin.val h; dsimp [i₀, iₙ] at this; omega
  let U₁ : upperTriangularAlg Φ n S := h • M₀ - diagUnit i₀ h
  have hU₁ : U₁ ∈ strictUpperIdeal Φ n S := by
    intro r
    rw [Subalgebra.coe_sub, Matrix.sub_apply, ← algebraMap_diagScalar (h • M₀) r,
      diagScalar_smul, coe_diagUnit, Matrix.single_apply]
    by_cases hr0 : r = i₀
    · subst hr0
      simp only [and_self, ↓reduceIte]
      dsimp [i₀]
      rw [hM₀_0, hh.eq, sub_self]
    · have hr0' : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ hr0 (Fin.ext h0)
      by_cases hrn : r.1 < n - 1
      · simp [Ne.symm hr0, hM₀_mid r hr0' hrn]
      · have hr_eq : r = iₙ := Fin.ext (by dsimp [iₙ]; omega)
        subst hr_eq
        simp only [h0n, false_and, ↓reduceIte, sub_zero]
        dsimp [iₙ]
        rw [hM₀_n]
        calc
          algebraMap Φ S (h * (h - 1)) = algebraMap Φ S (h * h - h) := by ring_nf
          _ = 0 := by rw [hh.eq, sub_self, map_zero]
  have hφ_h : φ (mkLie (diagUnit i₀ h)) = mkLie (diagUnit i₀ h + U₁) := by
    have h1 : diagUnit (R := R) i₀ h = h • diagUnit i₀ 1 := by simp
    rw [h1, map_smul, map_smul φ, hmkM₀, ← map_smul, add_sub_cancel]
  obtain ⟨ψ₁, g₁_1, g₂_1, hψ₁⟩ := lemma2_corner_iso hn hh φ hU₁ hφ_h
  let f : Φ := 1 - h
  have hf : IsIdempotentElem f := hh.one_sub
  let U₂ : upperTriangularAlg Φ n S := f • M₀ - diagUnit iₙ (-f)
  have hU₂ : U₂ ∈ strictUpperIdeal Φ n S := by
    intro r
    rw [Subalgebra.coe_sub, Matrix.sub_apply, ← algebraMap_diagScalar (f • M₀) r,
      diagScalar_smul, coe_diagUnit, Matrix.single_apply]
    by_cases hrn : r = iₙ
    · subst hrn
      simp only [and_self, ↓reduceIte]
      dsimp [iₙ, f]
      rw [hM₀_n]
      have h1 : (1 - h) * (h - 1) = -(1 - h) := by
        calc
          (1 - h) * (h - 1) = -(1 - h) * (1 - h) := by ring
          _ = -(1 - h) := by rw [neg_mul, hh.one_sub.eq]
      rw [h1, sub_self]
    · have hrn' : r.1 < n - 1 := by
        have : r.1 ≠ n - 1 := fun h0 ↦ hrn (Fin.ext (by dsimp [iₙ]; omega))
        omega
      by_cases hr0 : r.1 = 0
      · have hr_eq : r = i₀ := Fin.ext hr0
        subst hr_eq
        simp only [h0n.symm, false_and, ↓reduceIte, sub_zero]
        dsimp [i₀, f]
        rw [hM₀_0]
        calc
          algebraMap Φ S ((1 - h) * h) = algebraMap Φ S (h - h * h) := by ring_nf
          _ = 0 := by rw [hh.eq, sub_self, map_zero]
      · simp [Ne.symm hrn, hM₀_mid r (Nat.pos_of_ne_zero hr0) hrn']
  have hφ_f : φ (mkLie (diagUnit i₀ f)) = mkLie (diagUnit iₙ (-f) + U₂) := by
    have h1 : diagUnit (R := R) i₀ f = f • diagUnit i₀ 1 := by simp
    rw [h1, map_smul, map_smul φ, hmkM₀, ← map_smul, add_sub_cancel]
  obtain ⟨ψ₂, g₁_2, g₂_2, hψ₂⟩ := lemma3_corner_antiIso hn hf φ hU₂ hφ_f
  refine ⟨h, hh, ψ₁, ψ₂, glueUT hh g₁_1 g₁_2, glueDiagUnits hh g₂_1 g₂_2, fun M ↦ ?_⟩
  have hM_decomp : M = h • M + f • M := by
    rw [← add_smul]
    dsimp [f]
    rw [add_sub_cancel, one_smul]
  let A : upperTriangularAlg Φ n S := liftCornerAlgHom ψ₁.toAlgHom M
  let B : upperTriangularAlg Φ n S := - liftAntiCornerAlgHom ψ₂.toAlgHom M
  have hA : ∀ i j : Fin n, algebraMap Φ S h * (A : Matrix (Fin n) (Fin n) S) i j =
      (A : Matrix (Fin n) (Fin n) S) i j := fun i j ↦
    (ψ₁ (IdempotentCorner.proj (hh := hh) ((M : Matrix (Fin n) (Fin n) R) i j))).mul_val
  have hB : ∀ i j : Fin n, algebraMap Φ S (1 - h) * (B : Matrix (Fin n) (Fin n) S) i j =
      (B : Matrix (Fin n) (Fin n) S) i j := by
    intro i j
    simp only [B, Subalgebra.coe_neg, Matrix.neg_apply, liftAntiCornerAlgHom_apply, mul_neg]
    congr 1
    exact (MulOpposite.unop (ψ₂ (IdempotentCorner.proj (hh := hf)
      ((M : Matrix (Fin n) (Fin n) R) j.rev i.rev)))).mul_val
  have hglue := conj_glue_orth hh g₁_1 g₁_2 g₂_1 g₂_2 A B hA hB
  have hAB : A + B = liftCornerAlgHom ψ₁.toAlgHom M - liftAntiCornerAlgHom ψ₂.toAlgHom M :=
    (sub_eq_add_neg _ _).symm
  rw [hAB] at hglue
  have hB_conj : conjUnitriangular g₁_2 (conjDiagUnits g₂_2 B) =
      - conjUnitriangular g₁_2 (conjDiagUnits g₂_2 (liftAntiCornerAlgHom ψ₂.toAlgHom M)) := by
    simp [B, map_neg]
  rw [hglue, hB_conj, map_add, ← hψ₁ M, ← hψ₂ M, ← map_add, ← map_add, ← hM_decomp]

end Lemma3AndTheorem1

end Papers.arxiv_2607_06418
