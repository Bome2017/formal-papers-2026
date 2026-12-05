module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.BoundedArithmeticBB
public import Papers.arxiv_2602_19934.SeparationsBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separations of Bounded Arithmetic Theories and Open Problems

This module formalizes Section 4 (`separations.tex`) and the conditional solutions to the open
problems of Buss--Ressayre and Pollett (`introduction.tex:273-360`):

* `thm_bbsep`: `T^i_2 + BB(sΣ^b_{i+1}, b₂) ⊬ BB(sΣ^b_{i+1}, b₁)` when `b₁` super-polynomially
  dominates `b₂`.
* `thm_t2_not_proves_bb`: `T^i_2 ⊬ BB(sΣ^b_{i+1}, b)` for any unbounded valid `b`.
* `thm_lindsep`: `T^i_2 + LIND(sΣ^b_{i+1}, b₂) ⊬ LIND(sΣ^b_{i+1}, b₁)`.
* `thm_bblindsep` and `thm_bblindsep_full`: `T^i_2 + BB(Σ^b_{i+1}) ⊬ LIND(sΣ^b_{i+1}, b)` and
  `T^i_2 + BB(sΣ^b_{i+1}) ⊬ LIND(sΣ^b_{i+1}, b)` for any unbounded valid `b`.
* `thm_lindbbsep`: `T^i_2 + LIND(sΣ^b_{i+1}, b₂) ⊬ BB(sΣ^b_{i+1}, b₁)`.
* `buss_ressayre_separation` (`introduction.tex:306-314`): for `i ≥ 1`, under
  `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, both inclusions in `S^i_2 ⊊ S^1_2 + BB(Σ^b_{i+1}) ⊊ S^{i+1}_2`
  are strict.
* `pollett_separation` (`introduction.tex:316-318`): under `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`,
  `T^i_2 + LLIND(sΣ^b_{i+1}) ⊬ LLIND(Σ^b_{i+1})` (and over `PV_1`).
* `five_theory_chain` (Abstract (a) & Fig. 2, `introduction.tex:297, 327-360`): the full 5-theory
  strict inclusion poset and middle-layer incomparability.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Theory-reduct helper for `TPV i ∪ e0i.onTheory Γ` -/

private theorem reduct_models_T2_union {i : ℕ} (Γ : (PVLang 0).Theory) {M : Type}
    [(PVLang i).Structure M] [Nonempty M]
    [hM : M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory Γ)] :
    let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
    M ⊨ (T2 i ∪ Γ) := by
  let e0i := pvLangHom (Nat.zero_le i)
  let _ : (PVLang 0).Structure M := e0i.reduct M
  have hMT : M ⊨ TPV i := Theory.Model.mono hM Set.subset_union_left
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with hT2 | hΓ
  · have hmod := Theory.models_sentence_iff.mp (T2_subset_TPV i σ hT2)
      (Theory.ModelType.of (TPV i) M)
    exact (e0i.realize_onSentence (M := M) σ).mp hmod
  · exact (e0i.realize_onSentence (M := M) σ).mp
      (hM.realize_of_mem _ (Or.inr ⟨σ, hΓ, rfl⟩))

private theorem T2_mono {i j : ℕ} (hij : i ≤ j) : ∀ σ ∈ T2 i, T2 j ⊨ᵇ σ := by
  intro σ hσ
  rw [Theory.models_sentence_iff]
  intro M
  rcases hσ with h0 | ⟨m, φ, hφ, rfl⟩
  · exact M.is_model.realize_of_mem _ (Or.inl h0)
  · exact M.is_model.realize_of_mem _ (Or.inr ⟨m, φ, hφ.mono hij, rfl⟩)

private theorem S2_mono {i j : ℕ} (hij : i ≤ j) : ∀ σ ∈ S2 i, S2 j ⊨ᵇ σ := by
  intro σ hσ
  rw [Theory.models_sentence_iff]
  intro M
  rcases hσ with h0 | ⟨m, φ, hφ, rfl⟩
  · exact M.is_model.realize_of_mem _ (Or.inl h0)
  · exact M.is_model.realize_of_mem _ (Or.inr ⟨m, φ, hφ.mono hij, rfl⟩)

private theorem sep_of_verifier_collapse {i : ℕ} {P : Prop}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hcol : P → ∀ (pL : Polynomial ℕ) (V : List Bool × List Bool → Bool)
      (_ : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
        (encPair encBits encBits) encBool)
      (φ : (PVLang 0).BoundedFormula (Fin 0) 2),
      IsStrictPiB i φ →
      (∀ a b : ℕ,
        @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 0) 2 φ Fin.elim0 ![a, b] ↔
          (codeToBits0 b).length = pL.eval (codeToBits0 a).length ∧
            V (codeToBits0 a, codeToBits0 b) = true) →
      ∀ (wBnd : PVFunc 0 1), (∀ N : ℕ, wBnd.fn ![N] = 2 ^ (pL.eval N.size + 1)) →
      ∀ (φS : (PVLang 0).BoundedFormula (Fin 0) 2), IsStrictSigmaB (i + 1) φS →
      (∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (a b : M),
        φS.Realize Fin.elim0 ![a, b] ↔ φ.Realize Fin.elim0 ![a, b]) →
      {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} ∈
        DeltaPPoly (i + 1)) : ¬ P := by
  intro hP
  apply hsep
  intro L hL
  obtain ⟨pL, V, hV, φ, hφ, hLV, hφSpec⟩ := exists_strictPiB_verifier_of_mem_SigmaP_succ hL
  have hLeq : L =
      {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} :=
    Set.ext hLV
  rw [hLeq]
  obtain ⟨wBnd, hwBnd⟩ := mk_wBnd pL
  obtain ⟨φS, hφS, hφSEq⟩ := mk_strictSigma_of_strictPi φ hφ
  exact hcol hP pL V hV φ hφ hφSpec wBnd hwBnd φS hφS hφSEq

/-! ### Main Separation Theorems (`thm:bbsep`, `thm:lindsep`, `thm:bblindsep`, `thm:lindbbsep`) -/

private theorem prov_of_psi_entailed {i : ℕ} {Γ Δ : (PVLang 0).Theory} {b₁ wBnd : PVFunc 0 1}
    {φ φS : (PVLang 0).BoundedFormula (Fin 0) 2} {tBound : PVFunc i 2}
    {ψ : (PVLang i).BoundedFormula (Fin 2) 1}
    (hAll : ∀ σ ∈ Δ, (T2 i ∪ Γ) ⊨ᵇ σ)
    (hProp : (TPV 0 ∪ Δ) ⊨ᵇ psiSentence b₁ wBnd φS)
    (hφSEq : ∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (a b : M),
      φS.Realize Fin.elim0 ![a, b] ↔ φ.Realize Fin.elim0 ![a, b])
    (hBridge : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M],
      let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
      M ⊨ psiSentence b₁ wBnd φ → ∀ x : M, ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∀ (M : Type) [(PVLang i).Structure M]
      [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory Γ)] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z] := by
  intro M _ hM _ x
  have hMred := reduct_models_T2_union Γ (M := M) (hM := hM)
  let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
  have hM0 : M ⊨ TPV 0 := Theory.Model.mono hMred
    (Set.subset_union_of_subset_left Set.subset_union_left _)
  have hMΔ : M ⊨ (TPV 0 ∪ Δ) :=
    ⟨fun σ hσ => hσ.elim (hM0.realize_of_mem _) fun hδ =>
      Theory.models_sentence_iff.mp (hAll σ hδ) (Theory.ModelType.of (T2 i ∪ Γ) M)⟩
  have hPsiS : M ⊨ psiSentence b₁ wBnd φS :=
    Theory.models_sentence_iff.mp hProp (Theory.ModelType.of (TPV 0 ∪ Δ) M)
  have hPsi : M ⊨ psiSentence b₁ wBnd φ := by
    rw [realize_psiSentence] at hPsiS ⊢
    dsimp only at hPsiS ⊢
    intro N X hprem
    rcases hPsiS N X hprem with ⟨j, hj, hno⟩ | ⟨Y, hYb, hYhdr, hall⟩
    · exact Or.inl ⟨j, hj, fun z hz h => hno z hz ((hφSEq _ _).mpr h)⟩
    · exact Or.inr ⟨Y, hYb, hYhdr, fun j hj => (hφSEq _ _).mp (hall j hj)⟩
  have hMT : M ⊨ TPV i := Theory.Model.mono hM Set.subset_union_left
  exact hBridge M hPsi x

private theorem prov_of_phi_entailed {i : ℕ} {Γ Δ : (PVLang 0).Theory} {b₁ wBnd : PVFunc 0 1}
    {φ φS : (PVLang 0).BoundedFormula (Fin 0) 2} {tBound : PVFunc i 2}
    {ψ : (PVLang i).BoundedFormula (Fin 2) 1}
    (hAll : ∀ σ ∈ Δ, (T2 i ∪ Γ) ⊨ᵇ σ)
    (hProp : (TPV 0 ∪ Δ) ⊨ᵇ phiSentence b₁ wBnd φS)
    (hφSEq : ∀ {M : Type} [(PVLang 0).Structure M] [M ⊨ TPV 0] (a b : M),
      φS.Realize Fin.elim0 ![a, b] ↔ φ.Realize Fin.elim0 ![a, b])
    (hBridge : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M],
      let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
      M ⊨ phiSentence b₁ wBnd φ → ∀ x : M, ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∀ (M : Type) [(PVLang i).Structure M]
      [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory Γ)] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z] := by
  intro M _ hM _ x
  have hMred := reduct_models_T2_union Γ (M := M) (hM := hM)
  let _ : (PVLang 0).Structure M := (pvLangHom (Nat.zero_le i)).reduct M
  have hM0 : M ⊨ TPV 0 := Theory.Model.mono hMred
    (Set.subset_union_of_subset_left Set.subset_union_left _)
  have hMΔ : M ⊨ (TPV 0 ∪ Δ) :=
    ⟨fun σ hσ => hσ.elim (hM0.realize_of_mem _) fun hδ =>
      Theory.models_sentence_iff.mp (hAll σ hδ) (Theory.ModelType.of (T2 i ∪ Γ) M)⟩
  have hPhiS : M ⊨ phiSentence b₁ wBnd φS :=
    Theory.models_sentence_iff.mp hProp (Theory.ModelType.of (TPV 0 ∪ Δ) M)
  have hPhi : M ⊨ phiSentence b₁ wBnd φ := by
    rw [realize_phiSentence] at hPhiS ⊢
    dsimp only at hPhiS ⊢
    intro N X hprem
    obtain ⟨Y, hYb, hYhdr, hall⟩ := hPhiS N X hprem
    exact ⟨Y, hYb, hYhdr, fun j hj z hz h => (hφSEq _ _).mp (hall j hj z hz ((hφSEq _ _).mpr h))⟩
  have hMT : M ⊨ TPV i := Theory.Model.mono hM Set.subset_union_left
  exact hBridge M hPhi x

private theorem parallelism_sep_of_validTagged {i : ℕ} {b₁ : PVFunc 0 1} (hb₁ : IsValidBound b₁)
    {pL : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    {r q : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hST : parSearchProblem i (validTaggedScheme b₁ hb₁) pL V hV ∈
      StudentTeacherClass i (fun m => 1 + r m) q)
    (N₀ : ℕ)
    (hdom : ∀ n ≥ N₀, 2 ≤ b₁.fn ![n] ∧
      r (2 * n + 1 + n * b₁.fn ![n]) * q (2 * n + 1 + n * b₁.fn ![n]) < b₁.fn ![n]) :
    {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} ∈
      DeltaPPoly (i + 1) := by
  refine parallelism_separation_of_scheme (validTaggedScheme b₁ hb₁) pL V hV hr hq hST N₀
    (fun n => b₁.fn ![n])
    (PolynomiallyBounded.mono_of_le (g := fun n => n) (by fun_prop) hb₁.le_id)
    (fun n xs => encPair encUnary encBits (n, xs.flatten))
    computableInPolyTime_packTagged ?_
  intro n hn
  obtain ⟨h2, hlt⟩ := hdom n hn
  refine ⟨h2, fun xs hxs_len hxs_w => ?_⟩
  obtain ⟨hXlen, hnum, hcl, hget⟩ := validTaggedScheme_pack_spec b₁ hb₁ hxs_len hxs_w
  exact ⟨hnum, hcl, hget, by rw [hXlen]; exact hlt⟩

private theorem adaptivity_sep_of_validTagged {i : ℕ} {b₁ : PVFunc 0 1} (hb₁ : IsValidBound b₁)
    {pL : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) V
      (encPair encBits encBits) encBool)
    {r q : ℕ → ℕ}
    (hr : ComputableInPolyTime r encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hST : adaptSearchProblem i (validTaggedScheme b₁ hb₁) pL V hV ∈
      StudentTeacherClass i r q)
    (N₀ : ℕ)
    (hdom : ∀ n ≥ N₀, 2 ≤ b₁.fn ![n] ∧ r (2 * n + 1 + n * b₁.fn ![n]) ≤ b₁.fn ![n]) :
    {x : List Bool | ∃ y : List Bool, y.length = pL.eval x.length ∧ V (x, y) = true} ∈
      DeltaPPoly (i + 1) := by
  refine adaptivity_separation_of_scheme (validTaggedScheme b₁ hb₁) pL V hV hr hq hST N₀
    (fun n => b₁.fn ![n])
    (PolynomiallyBounded.mono_of_le (g := fun n => n) (by fun_prop) hb₁.le_id)
    (fun n xs => encPair encUnary encBits (n, xs.flatten))
    computableInPolyTime_packTagged ?_
  intro n hn
  obtain ⟨h2, hle⟩ := hdom n hn
  refine ⟨h2, fun xs hxs_len hxs_w => ?_⟩
  obtain ⟨hXlen, hnum, hcl, hget⟩ := validTaggedScheme_pack_spec b₁ hb₁ hxs_len hxs_w
  exact ⟨hnum, hcl, hget, by rw [hXlen]; exact hle⟩

/-- **Theorem (`thm:bbsep`, `introduction.tex:273-275`, `separations.tex:61-64`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for valid bounds `b₁, b₂` with `b₁` unbounded, both
satisfying `HasSquarePolyDoubling`, and `SuperPolyDominates b₁ b₂`,
`T^i_2 + BB(sΣ^b_{i+1}, b₂) ⊬ BB(sΣ^b_{i+1}, b₁)` (in fact even over `BB(bΣ^b_{i+1}, b₂)`). -/
theorem thm_bbsep {i : ℕ} {b₁ b₂ : PVFunc 0 1}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hb₁ : IsValidBound b₁) (hb₂ : IsValidBound b₂)
    (hunbdd₁ : IsUnbounded (fun n => b₁.fn ![n]))
    (hsq₁ : HasSquarePolyDoubling (fun n => b₁.fn ![n]))
    (hsq₂ : HasSquarePolyDoubling (fun n => b₂.fn ![n]))
    (hdom : SuperPolyDominates (fun n => b₁.fn ![n]) (fun n => b₂.fn ![n])) :
    ∃ σ ∈ bbBScheme pvId b₁ (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ bbBScheme pvId b₂ (fun {_} χ => IsBSigmaB b₂ (i + 1) χ)) ⊨ᵇ σ := by
  by_contra hAll
  push Not at hAll
  refine sep_of_verifier_collapse hsep (fun hAll pL V hV φ hφ hφSpec wBnd hwBnd φS hφS hφSEq => ?_)
    hAll
  let scheme := validTaggedScheme b₁ hb₁
  let P := parSearchProblem i scheme pL V hV
  obtain ⟨tBound, ψ, hψQF, htBound, hSound, hBridge⟩ :=
    psi_prov_implies_par_prov hb₁ hV hφ hφSpec wBnd hwBnd
  have hProv := prov_of_psi_entailed hAll (prop_psi hb₁ wBnd φS hφS) hφSEq hBridge
  obtain ⟨R, M, E, hST⟩ := thm_bb_witness hb₂ hsq₂ P tBound htBound ψ hψQF hSound hProv
  have hST' : P ∈ StudentTeacherClass i (fun _ => 1 + R) (fun m => M * (b₂.fn ![m] + 1) ^ E +
    1) := by
    convert hST using 2; funext _; omega
  obtain ⟨N₀, hN₀⟩ := poly_b2_lt_b1_tagged hb₁.mono hb₁.le_id hunbdd₁ hsq₁ hb₂.mono hdom
    (R * M + R) E
  refine parallelism_sep_of_validTagged hb₁ hV (.const R)
    (ComputableInPolyTime.unary_add.comp
      ((computableInPolyTime_polyB_unary hb₂ M E).prod (.const 1)))
    hST' N₀ fun n hn => ?_
  obtain ⟨h2, hlt⟩ := hN₀ n hn
  refine ⟨h2, ?_⟩
  have hrew : R * (M * (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) ^ E + 1) =
      R * M * (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) ^ E + R := by ring
  have hle : R * M * (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) ^ E + R ≤
      (R * M + R) * (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) ^ E + (R * M + R) := by
    have hpow := Nat.one_le_pow E (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) (Nat.succ_pos _)
    nlinarith
  dsimp only [Function.comp_apply]
  omega

/-- **Base separation (`T^i_2 ⊬ BB(sΣ^b_{i+1}, b)` for unbounded `b`)**:
Under `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, `T^i_2` does not prove `BB(sΣ^b_{i+1}, b)` for any valid
unbounded `b` (covers `b₂ = 0` in `introduction.tex:311` and the bottom arrow of Fig. 2). -/
theorem thm_t2_not_proves_bb {i : ℕ} {b : PVFunc 0 1}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hb : IsValidBound b) (hunbdd : IsUnbounded (fun n => b.fn ![n])) :
    ∃ σ ∈ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ), ¬ T2 i ⊨ᵇ σ := by
  by_contra hAll
  push Not at hAll
  refine sep_of_verifier_collapse hsep (fun hAll pL V hV φ hφ hφSpec wBnd hwBnd φS hφS hφSEq => ?_)
    hAll
  let scheme := validTaggedScheme b hb
  let P := parSearchProblem i scheme pL V hV
  obtain ⟨tBound, ψ, hψQF, htBound, hSound, hBridge⟩ :=
    psi_prov_implies_par_prov hb hV hφ hφSpec wBnd hwBnd
  have hAll' : ∀ σ ∈ bbBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      (T2 i ∪ (∅ : (PVLang 0).Theory)) ⊨ᵇ σ := by
    simpa only [Set.union_empty] using hAll
  have hProv0 := prov_of_psi_entailed hAll' (prop_psi hb wBnd φS hφS) hφSEq hBridge
  have hProv : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z] := by
    intro M _ hM _ x
    have hM' : M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory ∅) := by
      simpa only [Language.LHom.onTheory, Set.image_empty, Set.union_empty] using hM
    exact hProv0 M x
  obtain ⟨R, hST⟩ := thm_tpv_kpt_witness P tBound htBound ψ hψQF hSound hProv
  have hST' : P ∈ StudentTeacherClass i (fun _ => 1 + R) (fun _ => 1) := by
    convert hST using 2; funext _; omega
  obtain ⟨N₀, hN₀⟩ := hunbdd (max 2 (R + 1))
  refine parallelism_sep_of_validTagged hb hV (.const R) (.const 1) hST' N₀ fun n hn => ?_
  have hbig : max 2 (R + 1) ≤ b.fn ![n] := hN₀.trans (hb.mono _ _ hn)
  exact ⟨(le_max_left _ _).trans hbig, by have := (le_max_right 2 (R + 1)).trans hbig; omega⟩

/-- **Theorem (`thm:lindsep`, `introduction.tex:279-281`, `separations.tex:61-64`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for valid bounds `b₁, b₂` with `b₁` unbounded, both
satisfying `HasSquarePolyDoubling`, and `SuperPolyDominates b₁ b₂`,
`T^i_2 + LIND(sΣ^b_{i+1}, b₂) ⊬ LIND(sΣ^b_{i+1}, b₁)`. -/
theorem thm_lindsep {i : ℕ} {b₁ b₂ : PVFunc 0 1}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hb₁ : IsValidBound b₁) (hb₂ : IsValidBound b₂)
    (hunbdd₁ : IsUnbounded (fun n => b₁.fn ![n]))
    (hsq₁ : HasSquarePolyDoubling (fun n => b₁.fn ![n]))
    (hsq₂ : HasSquarePolyDoubling (fun n => b₂.fn ![n]))
    (hdom : SuperPolyDominates (fun n => b₁.fn ![n]) (fun n => b₂.fn ![n])) :
    ∃ σ ∈ lindBScheme pvId b₁ (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ lindBScheme pvId b₂ (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ σ := by
  by_contra hAll
  push Not at hAll
  refine sep_of_verifier_collapse hsep (fun hAll pL V hV φ hφ hφSpec wBnd hwBnd φS hφS hφSEq => ?_)
    hAll
  let scheme := validTaggedScheme b₁ hb₁
  let P := adaptSearchProblem i scheme pL V hV
  obtain ⟨tBound, ψ, hψQF, htBound, hSound, hBridge⟩ :=
    phi_prov_implies_adapt_prov hb₁ hV hφ hφSpec wBnd hwBnd
  have hProv := prov_of_phi_entailed hAll (prop_phi hb₁ wBnd φS hφS) hφSEq hBridge
  obtain ⟨M, E, hST⟩ := thm_lind_witness hb₂ hsq₂ P tBound htBound ψ hψQF hSound hProv
  obtain ⟨N₀, hN₀⟩ := poly_b2_lt_b1_tagged hb₁.mono hb₁.le_id hunbdd₁ hsq₁ hb₂.mono hdom (M + 1) E
  refine adaptivity_sep_of_validTagged hb₁ hV
    (ComputableInPolyTime.unary_add.comp
      ((computableInPolyTime_polyB_unary hb₂ M E).prod (.const 1)))
    (.const 1) hST N₀ fun n hn => ?_
  obtain ⟨h2, hlt⟩ := hN₀ n hn
  refine ⟨h2, ?_⟩
  have hle : M * (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) ^ E + 1 ≤
      (M + 1) * (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) ^ E + (M + 1) := by
    have hpow := Nat.one_le_pow E (b₂.fn ![2 * n + 1 + n * b₁.fn ![n] ] + 1) (Nat.succ_pos _)
    nlinarith
  dsimp only [Function.comp_apply]
  omega

/-- **Theorem (`thm:bblindsep`, full non-strict form, `introduction.tex:289-291`,
`separations.tex:65-72`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for ANY unbounded valid `PV_1` bound `b`,
`T^i_2 + BB(Σ^b_{i+1}) ⊬ LIND(sΣ^b_{i+1}, b)`. -/
theorem thm_bblindsep_full {i : ℕ} {b : PVFunc 0 1}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hb : IsValidBound b) (hunbdd : IsUnbounded (fun n => b.fn ![n])) :
    ∃ σ ∈ lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ)) ⊨ᵇ σ := by
  by_contra hAll
  push Not at hAll
  refine sep_of_verifier_collapse hsep (fun hAll pL V hV φ hφ hφSpec wBnd hwBnd φS hφS hφSEq => ?_)
    hAll
  let scheme := validTaggedScheme b hb
  let P := adaptSearchProblem i scheme pL V hV
  obtain ⟨tBound, ψ, hψQF, htBound, hSound, hBridge⟩ :=
    phi_prov_implies_adapt_prov hb hV hφ hφSpec wBnd hwBnd
  have hProv := prov_of_phi_entailed hAll (prop_phi hb wBnd φS hφS) hφSEq hBridge
  obtain ⟨R, M, E, hST⟩ := thm_bb_witness_full P tBound htBound ψ hψQF hSound hProv
  obtain ⟨N₀, hN₀⟩ := hunbdd (max 2 (R + 1))
  have hqComp : ComputableInPolyTime (fun m : ℕ => M * (m + 1) ^ E + 1) encUnary encUnary := by
    have h1 := ComputableInPolyTime.unary_add.comp ((computableInPolyTime_polyB_unary
      isValidBound_pvIdFn M E).prod (.const 1))
    convert h1 using 1; funext m; simp [pvIdFn_fn]
  refine adaptivity_sep_of_validTagged hb hV (.const (R + 1)) hqComp hST N₀ fun n hn => ?_
  have hbig : max 2 (R + 1) ≤ b.fn ![n] := hN₀.trans (hb.mono _ _ hn)
  exact ⟨(le_max_left _ _).trans hbig, (le_max_right 2 (R + 1)).trans hbig⟩

/-- **Theorem (`thm:bblindsep`, strict form, `introduction.tex:289-291`)**:
`T^i_2 + BB(sΣ^b_{i+1}) ⊬ LIND(sΣ^b_{i+1}, b)` for any unbounded valid `PV_1` bound `b`. -/
theorem thm_bblindsep {i : ℕ} {b : PVFunc 0 1}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hb : IsValidBound b) (hunbdd : IsUnbounded (fun n => b.fn ![n])) :
    ∃ σ ∈ lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ σ := by
  obtain ⟨σ, hσ, hnot⟩ := thm_bblindsep_full (i := i) hsep hb hunbdd
  refine ⟨σ, hσ, fun hprov => hnot ?_⟩
  rw [Theory.models_sentence_iff] at hprov ⊢
  intro M
  have hMsub : M.Carrier ⊨ (T2 i ∪ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ)) := by
    refine ⟨fun τ hτ => ?_⟩
    rcases hτ with hT2 | ⟨m, χ, hχ, rfl⟩
    · exact M.is_model.realize_of_mem _ (Or.inl hT2)
    · exact M.is_model.realize_of_mem _ (Or.inr ⟨m, χ, hχ.isBArith, rfl⟩)
  exact hprov (Theory.ModelType.of (T2 i ∪ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ))
    M.Carrier)

/-- **Theorem (`thm:lindbbsep`, `introduction.tex:293-295`, `separations.tex:74-78`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then for valid bounds `b₁, b₂` with `b₁` unbounded, both
satisfying `HasSquarePolyDoubling`, and `SuperPolyDominates b₁ b₂`,
`T^i_2 + LIND(sΣ^b_{i+1}, b₂) ⊬ BB(sΣ^b_{i+1}, b₁)`. -/
theorem thm_lindbbsep {i : ℕ} {b₁ b₂ : PVFunc 0 1}
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1))
    (hb₁ : IsValidBound b₁) (hb₂ : IsValidBound b₂)
    (hunbdd₁ : IsUnbounded (fun n => b₁.fn ![n]))
    (hsq₁ : HasSquarePolyDoubling (fun n => b₁.fn ![n]))
    (hsq₂ : HasSquarePolyDoubling (fun n => b₂.fn ![n]))
    (hdom : SuperPolyDominates (fun n => b₁.fn ![n]) (fun n => b₂.fn ![n])) :
    ∃ σ ∈ bbBScheme pvId b₁ (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ lindBScheme pvId b₂ (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ σ := by
  by_contra hAll
  push Not at hAll
  refine sep_of_verifier_collapse hsep (fun hAll pL V hV φ hφ hφSpec wBnd hwBnd φS hφS hφSEq => ?_)
    hAll
  let scheme := validTaggedScheme b₁ hb₁
  let P := parSearchProblem i scheme pL V hV
  obtain ⟨tBound, ψ, hψQF, htBound, hSound, hBridge⟩ :=
    psi_prov_implies_par_prov hb₁ hV hφ hφSpec wBnd hwBnd
  have hProv := prov_of_psi_entailed hAll (prop_psi hb₁ wBnd φS hφS) hφSEq hBridge
  obtain ⟨M, E, hST⟩ := thm_lind_witness hb₂ hsq₂ P tBound htBound ψ hψQF hSound hProv
  have hST' : P ∈ StudentTeacherClass i (fun m => 1 + M * (b₂.fn ![m] + 1) ^ E) (fun _ => 1) := by
    convert hST using 2; funext _; omega
  obtain ⟨N₀, hN₀⟩ := poly_b2_lt_b1_tagged hb₁.mono hb₁.le_id hunbdd₁ hsq₁ hb₂.mono hdom M E
  refine parallelism_sep_of_validTagged hb₁ hV
    (computableInPolyTime_polyB_unary hb₂ M E) (.const 1) hST' N₀ fun n hn => ?_
  obtain ⟨h2, hlt⟩ := hN₀ n hn
  exact ⟨h2, by omega⟩

/-! ### Conditional solutions to Buss--Ressayre, Pollett, and the 5-theory poset -/

private theorem hsq_idFn : HasSquarePolyDoubling (fun n => (pvIdFn 0).fn ![n]) := by
  convert standard_bounds_hasSquarePolyDoubling.1 using 1
  funext n; exact pvIdFn_fn 0 ![n]

private theorem hsq_bitLen : HasSquarePolyDoubling (fun n => (pvBitLen 0).fn ![n]) := by
  refine ⟨2, by omega, 4, fun n hn => ?_⟩
  simp only [pvBitLen_fn, Matrix.cons_val_zero]
  have hsz2 : 2 ≤ n.size := by
    have h4 : (4 : ℕ).size = 3 := by decide
    have := Nat.size_le_size hn; omega
  have hlt : n ^ 2 < 2 ^ (2 * n.size) := by
    have h1 := Nat.lt_size_self n
    calc n ^ 2 = n * n := sq n
      _ < 2 ^ n.size * 2 ^ n.size := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (2 * n.size) := by rw [← pow_add, two_mul]
  have hle : (n ^ 2).size ≤ 2 * n.size := Nat.size_le.mpr hlt
  nlinarith

private theorem hunbdd_idFn : IsUnbounded (fun n => (pvIdFn 0).fn ![n]) := fun M =>
  ⟨M, by simp [pvIdFn_fn]⟩

private theorem hunbdd_bitLen : IsUnbounded (fun n => (pvBitLen 0).fn ![n]) := fun M =>
  ⟨2 ^ M, by
    simp only [pvBitLen_fn, Matrix.cons_val_zero]
    have h : (2 ^ M).size = M + 1 := Nat.size_pow
    omega⟩

private theorem sq_le_two_pow {q : ℕ} (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ']
    nlinarith

private theorem hdom_id_bitLen :
    SuperPolyDominates (fun n => (pvIdFn 0).fn ![n]) (fun n => (pvBitLen 0).fn ![n]) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    refine ⟨2, fun x hx => ?_⟩
    simp only [pvIdFn_fn, pvBitLen_fn, Matrix.cons_val_zero, pow_zero]
    omega
  · let Q := max 4 (2 * k + 4)
    refine ⟨2 ^ ((k + 1) * Q), fun x hx => ?_⟩
    simp only [pvIdFn_fn, pvBitLen_fn, Matrix.cons_val_zero]
    have hx_pos : 0 < x := lt_of_lt_of_le (Nat.two_pow_pos _) hx
    have hm_ge : (k + 1) * Q ≤ Nat.log 2 x := by
      have h := Nat.log_mono_right (b := 2) hx
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
    set m := Nat.log 2 x
    set q := m / (k + 1)
    have hq_ge : Q ≤ q := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    have hq4 : 4 ≤ q := le_trans (le_max_left _ _) hq_ge
    have hq2k : 2 * k + 4 ≤ q := le_trans (le_max_right _ _) hq_ge
    have hm_lt : m + 1 ≤ (k + 1) * (q + 1) := by
      have h := Nat.lt_mul_div_succ m (by omega : 0 < k + 1)
      change m < (k + 1) * (q + 1) at h
      omega
    have hlin_lt : (k + 1) * (q + 1) < 2 ^ q := by
      have hsq := sq_le_two_pow hq4
      nlinarith
    have hsz_le : x.size ≤ m + 1 := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) x)
    calc x.size ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left hsz_le k
      _ ≤ ((k + 1) * (q + 1)) ^ k := Nat.pow_le_pow_left hm_lt k
      _ < (2 ^ q) ^ k := Nat.pow_lt_pow_left hlin_lt hk
      _ = 2 ^ (q * k) := by rw [← pow_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by
          have h := Nat.div_mul_le_self m (k + 1)
          change q * (k + 1) ≤ m at h
          nlinarith)
      _ ≤ x := Nat.pow_log_le_self 2 (by omega)

/-- **Buss--Ressayre Open Problem (`introduction.tex:306-314`)**:
For every `i ≥ 1` (`i + 1`), if `Σ^p_{i+2} ⊈ Δ^p_{i+2}/poly`, then in the inclusion chain
`S^{i+1}_2 ⊆ S^1_2 + BB(Σ^b_{i+2}) ⊆ S^{i+2}_2`, BOTH inclusions are strict. -/
theorem buss_ressayre_separation (i : ℕ)
    (hsep : ¬ SigmaP (i + 2) encBits ⊆ DeltaPPoly (i + 2)) :
    (∀ σ ∈ S2 (i + 1), (S2 1 ∪ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ)) ⊨ᵇ σ) ∧
    (∀ σ ∈ (S2 1 ∪ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ)), S2 (i + 2) ⊨ᵇ σ) ∧
    (∃ σ ∈ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ), ¬ S2 (i + 1) ⊨ᵇ σ) ∧
    (∃ σ ∈ S2 (i + 2), ¬ (S2 1 ∪ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ)) ⊨ᵇ σ) := by
  refine ⟨theorem_bb_proves_lind i, ?_, ?_, ?_⟩
  · intro σ hσ
    rcases hσ with hS1 | hBB
    · exact S2_mono (by omega) σ hS1
    · exact theorem_sot_proves_bb1 (i + 1) σ hBB
  · obtain ⟨σ, hσ, hnot⟩ := thm_t2_not_proves_bb (i := i + 1) hsep isValidBound_pvIdFn hunbdd_idFn
    rcases hσ with ⟨m, χ, hχ, rfl⟩
    refine ⟨_, ⟨m, χ, hχ.isBArith, rfl⟩, fun hprov => hnot ?_⟩
    rw [Theory.models_sentence_iff] at hprov ⊢
    intro M
    have hMS : M.Carrier ⊨ S2 (i + 1) := ⟨fun τ hτ =>
      Theory.models_sentence_iff.mp (S2_subset_T2 (i + 1) τ hτ) M⟩
    exact hprov (Theory.ModelType.of (S2 (i + 1)) M.Carrier)
  · obtain ⟨σ, hσ, hnot⟩ := thm_bblindsep_full (i := i + 1) hsep isValidBound_pvIdFn hunbdd_idFn
    rcases hσ with ⟨m, χ, hχ, rfl⟩
    refine ⟨_, Or.inr ⟨m, χ, hχ.isBArith, rfl⟩, fun hprov => hnot ?_⟩
    rw [Theory.models_sentence_iff] at hprov ⊢
    intro M
    have hMS1BB : M.Carrier ⊨ (S2 1 ∪ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ)) := by
      refine ⟨fun τ hτ => ?_⟩
      rcases hτ with hS1 | hBB
      · have hTi1 : M.Carrier ⊨ T2 (i + 1) := Theory.Model.mono M.is_model Set.subset_union_left
        have hT1 : M.Carrier ⊨ T2 1 := ⟨fun ρ hρ =>
          Theory.models_sentence_iff.mp (T2_mono (by omega) ρ hρ)
            (Theory.ModelType.of (T2 (i + 1)) M.Carrier)⟩
        exact Theory.models_sentence_iff.mp (S2_subset_T2 1 τ hS1)
          (Theory.ModelType.of (T2 1) M.Carrier)
      · exact M.is_model.realize_of_mem _ (Or.inr hBB)
    exact hprov (Theory.ModelType.of (S2 1 ∪ bbScheme pvId (fun {_} φ => IsSigmaB (i + 2) φ))
      M.Carrier)

/-- **Pollett's Open Problem (`introduction.tex:316-318`)**:
If `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, then `T^i_2 + LLIND(sΣ^b_{i+1}) ⊬ LLIND(Σ^b_{i+1})`
(and in particular `PV_1 + LLIND(sΣ^b_{i+1}) ⊬ LLIND(Σ^b_{i+1})`). -/
theorem pollett_separation (i : ℕ)
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1)) :
    ∃ σ ∈ llindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ),
      ¬ (T2 i ∪ llindScheme pvId (fun {_} φ => IsStrictSigmaB (i + 1) φ)) ⊨ᵇ σ := by
  by_contra hAll
  push Not at hAll
  obtain ⟨σ, hσ, hnot⟩ := thm_lindbbsep (i := i) hsep isValidBound_pvIdFn isValidBound_pvBitLen
    hunbdd_idFn hsq_idFn hsq_bitLen hdom_id_bitLen
  apply hnot
  rw [Theory.models_sentence_iff]
  intro M
  have hM0 : M.Carrier ⊨ TPV 0 := Theory.Model.mono M.is_model
    (Set.subset_union_of_subset_left Set.subset_union_left _)
  have hMllind : M.Carrier ⊨ (TPV 0 ∪ llindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) fun hll =>
      Theory.models_sentence_iff.mp (hAll τ hll) M⟩
  rcases hσ with ⟨m, χ, hχ, rfl⟩
  exact Theory.models_sentence_iff.mp (allen_llind_proves_bb i _ ⟨m, χ, hχ.isBArith, rfl⟩)
    (Theory.ModelType.of (TPV 0 ∪ llindScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ)) M.Carrier)

/-- **Five-Theory Poset (`introduction.tex:297, 327-360`, Abstract (a), Fig. 2)**:
Under `Σ^p_{i+1} ⊈ Δ^p_{i+1}/poly`, the five theories
`T^i_2`, `T^i_2 + BB(sΣ^b_{i+1}, log)`, `T^i_2 + BB(Σ^b_{i+1})`, `T^i_2 + LLIND(sΣ^b_{i+1})`,
and `S^{i+1}_2` form a strict diamond poset with `T^i_2 + BB(Σ^b_{i+1})` and
`T^i_2 + LLIND(sΣ^b_{i+1})` incomparable. -/
theorem five_theory_chain (i : ℕ)
    (hsep : ¬ SigmaP (i + 1) encBits ⊆ DeltaPPoly (i + 1)) :
    -- (1) `T^i_2 ⊊ T^i_2 + BB(sΣ^b_{i+1}, log)`
    (∃ σ ∈ bbBScheme pvId (pvBitLen 0) (fun {_} χ => IsStrictSigmaB (i + 1) χ), ¬ T2 i ⊨ᵇ σ) ∧
    -- (2) `T^i_2 + BB(sΣ^b_{i+1}, log) ⊊ T^i_2 + BB(Σ^b_{i+1})`
    (∃ σ ∈ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ bbBScheme pvId (pvBitLen 0) (fun {_} χ => IsBSigmaB (pvBitLen 0) (i + 1) χ)) ⊨ᵇ σ) ∧
    -- (3) `T^i_2 + BB(sΣ^b_{i+1}, log) ⊆ T^i_2 + LLIND(sΣ^b_{i+1})` (strict)
    (∀ σ ∈ bbBScheme pvId (pvBitLen 0) (fun {_} χ => IsBSigmaB (pvBitLen 0) (i + 1) χ),
      (T2 i ∪ llindScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ σ) ∧
    -- (4) Middle-layer incomparability: `BB(Σ^b_{i+1}) ⊬ LLIND(sΣ^b_{i+1})` and `LLIND(sΣ^b_{i+1})
    -- ⊬ BB(sΣ^b_{i+1})`
    (∃ σ ∈ llindScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ)) ⊨ᵇ σ) ∧
    (∃ σ ∈ bbScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ llindScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ σ) ∧
    -- (5) Both strictly below `S^{i+1}_2` (over `T^i_2`):
    (∃ σ ∈ lindScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ)) ⊨ᵇ σ) ∧
    (∃ σ ∈ lindScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ),
      ¬ (T2 i ∪ llindScheme pvId (fun {_} χ => IsStrictSigmaB (i + 1) χ)) ⊨ᵇ σ) :=
  ⟨thm_t2_not_proves_bb hsep isValidBound_pvBitLen hunbdd_bitLen,
   thm_bbsep hsep isValidBound_pvIdFn isValidBound_pvBitLen hunbdd_idFn hsq_idFn hsq_bitLen
     hdom_id_bitLen,
   theorem_llind_proves_bb isValidBound_pvBitLen i,
   thm_bblindsep_full hsep isValidBound_pvBitLen hunbdd_bitLen,
   thm_lindbbsep hsep isValidBound_pvIdFn isValidBound_pvBitLen hunbdd_idFn hsq_idFn hsq_bitLen
     hdom_id_bitLen,
   thm_bblindsep_full hsep isValidBound_pvIdFn hunbdd_idFn,
   thm_lindsep hsep isValidBound_pvIdFn isValidBound_pvBitLen hunbdd_idFn hsq_idFn hsq_bitLen
     hdom_id_bitLen⟩

end Papers.arxiv_2602_19934
