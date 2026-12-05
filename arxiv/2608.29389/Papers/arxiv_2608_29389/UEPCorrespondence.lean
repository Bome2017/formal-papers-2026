module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, "On systematicity of linear
   function-correcting codes", arXiv:2608.29389 (v1), https://arxiv.org/abs/2608.29389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29389.Defs

/-!
# Correspondence Between Function-Separation Distance and UEP Parameters

Establishes the dictionary identifying classical unequal error protection (UEP) parameters
(output-coordinate, input-coordinate, block-projection, and component separations) as
function-separation distances, and proves the kernel relative-distance formula and adapted-basis
separation-vector representation for linear encodings.

## Main declarations

* `Papers.arxiv_2608_29389.funcSepDist_comp_eval_eq_outputSep`: output UEP parameter `a_i(C)`
  as `δ_Enc(pr_i ∘ Enc)` for linear `Enc`.
* `Papers.arxiv_2608_29389.funcSepDist_coord_eq_inputSep` and
  `funcSepDist_coord_eq_matrixInputSep`: input UEP parameter `s_i^B(Enc)` and matrix form `s_i(G)`.
* `Papers.arxiv_2608_29389.funcSepDist_blockProj_eq_iInf_inputSep` and
  `funcSepDist_blockProj_eq_iInf_matrixInputSep`: block-projection separation `δ_Enc(π_J^B)`.
* `Papers.arxiv_2608_29389.funcSepDist_compProj_eq_compSep`: component UEP parameter `s_i^V(Enc)`.
* `Papers.arxiv_2608_29389.relMinDist`: relative minimum Hamming distance `d(C, D)` in `ℕ∞`.
* `Papers.arxiv_2608_29389.funcSepDist_eq_relMinDist`: kernel formula
  `δ_Enc(f) = d(C, Enc(ker f))`.
* `Papers.arxiv_2608_29389.isFunctionCorrectingCode_iff_relMinDist`: criterion for systematic
  linear `(f, t)`-FCCs.
* `Papers.arxiv_2608_29389.funcSepDist_eq_iInf_matrixInputSep`: separation-vector representation
  `δ_Enc(f) = min_{i < l} s_i(G_B(Enc))` in a kernel-adapted basis `B`.

## Source correspondence

* `thm:output-uep` (`systematicity.tex:490-505`): `funcSepDist_comp_eval_eq_outputSep`
* `thm:input-uep` (`systematicity.tex:522-538`): `funcSepDist_coord_eq_inputSep`,
  `funcSepDist_coord_eq_matrixInputSep`
* `cor:block-projection` (`systematicity.tex:541-552`): `funcSepDist_blockProj_eq_iInf_inputSep`,
  `funcSepDist_blockProj_eq_iInf_matrixInputSep`
* `thm:component-uep` (`systematicity.tex:554-568`): `funcSepDist_compProj_eq_compSep`
* `thm:kernel-formula` (`systematicity.tex:582-627`): `relMinDist`, `funcSepDist_eq_relMinDist`
* `cor:linear-fcc-criterion` (`systematicity.tex:651-661`):
  `isFunctionCorrectingCode_iff_relMinDist`
* `thm:adapted-basis` (`systematicity.tex:677-722`): `funcSepDist_eq_iInf_matrixInputSep`
-/

namespace Papers.arxiv_2608_29389

open scoped Matrix

@[expose] public section

section UEPDictionary

variable {F : Type*} [Field F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Proposition `thm:output-uep`: for a linear map `Enc : V →ₗ[F] (Fin n → F)` with image code
`C = LinearMap.range Enc`, `δ_Enc(pr_i ∘ Enc) = a_i(C)`. -/
theorem funcSepDist_comp_eval_eq_outputSep {n : ℕ} (Enc : V →ₗ[F] (Fin n → F)) (i : Fin n) :
    funcSepDist Enc (fun v ↦ Enc v i) = outputSep (LinearMap.range Enc) i := by
  apply le_antisymm
  · rw [outputSep_def, le_sInf_iff]
    rintro _ ⟨c, ⟨w, rfl⟩, hci, rfl⟩
    have hw : Enc w i ≠ Enc 0 i := by
      simpa using hci
    have hle := funcSepDist_le_of_ne Enc (fun v ↦ Enc v i) hw
    rwa [map_zero, hammingDist_zero_right] at hle
  · rw [funcSepDist_def, le_sInf_iff]
    rintro _ ⟨u, v, huv, rfl⟩
    have hc : Enc (u - v) ∈ LinearMap.range Enc := LinearMap.mem_range_self Enc (u - v)
    have hci : Enc (u - v) i ≠ 0 := by
      rw [map_sub, Pi.sub_apply, sub_ne_zero]
      exact huv
    have hle := outputSep_le_of_mem hc hci
    rw [map_sub] at hle
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
    exact hle

/-- Proposition `thm:input-uep` (general encoding): `δ_Enc(π_i^B) = s_i^B(Enc)`. -/
theorem funcSepDist_coord_eq_inputSep {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) :
    funcSepDist Enc (fun v ↦ B.equivFun v i) = inputSep Enc B i := rfl

/-- Proposition `thm:input-uep` (linear encoding): `δ_Enc(π_i^B) = s_i(G_B(Enc))`. -/
theorem funcSepDist_coord_eq_matrixInputSep {k n : ℕ} (Enc : V →ₗ[F] (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) :
    funcSepDist Enc (fun v ↦ B.equivFun v i) = matrixInputSep (genMatrix B Enc) i := by
  rw [funcSepDist_coord_eq_inputSep, inputSep_eq_matrixInputSep]

/-- Corollary `cor:block-projection` (general encoding): for `J : Finset (Fin k)`, the
function-separation distance of the coordinate restriction `π_J^B` equals `⨅ i ∈ J, s_i^B(Enc)`. -/
theorem funcSepDist_blockProj_eq_iInf_inputSep {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) (J : Finset (Fin k)) :
    funcSepDist Enc (fun v (j : J) ↦ B.equivFun v j) = ⨅ i ∈ J, inputSep Enc B i := by
  apply le_antisymm
  · rw [le_iInf₂_iff]
    intro i hi
    rw [inputSep_def, le_sInf_iff]
    rintro _ ⟨u, v, huv, rfl⟩
    have hne : (fun j : J ↦ B.equivFun u j) ≠ (fun j : J ↦ B.equivFun v j) := by
      intro heq
      exact huv (congr_fun heq ⟨i, hi⟩)
    exact funcSepDist_le_of_ne Enc (fun v (j : J) ↦ B.equivFun v j) hne
  · rw [funcSepDist_def, le_sInf_iff]
    rintro _ ⟨u, v, huv, rfl⟩
    have hex : ∃ i ∈ J, B.equivFun u i ≠ B.equivFun v i := by
      by_contra hall
      push Not at hall
      apply huv
      ext ⟨i, hi⟩
      exact hall i hi
    rcases hex with ⟨i, hi, hne⟩
    exact iInf₂_le_of_le i hi (inputSep_le_of_ne Enc B hne)

/-- Corollary `cor:block-projection` (linear encoding): `δ_Enc(π_J^B) = ⨅ i ∈ J, s_i(G_B(Enc))`. -/
theorem funcSepDist_blockProj_eq_iInf_matrixInputSep {k n : ℕ} (Enc : V →ₗ[F] (Fin n → F))
    (B : Module.Basis (Fin k) F V) (J : Finset (Fin k)) :
    funcSepDist Enc (fun v (j : J) ↦ B.equivFun v j) =
      ⨅ i ∈ J, matrixInputSep (genMatrix B Enc) i := by
  rw [funcSepDist_blockProj_eq_iInf_inputSep]
  refine iInf_congr fun i ↦ iInf_congr fun _ ↦ ?_
  exact inputSep_eq_matrixInputSep Enc B i

/-- Proposition `thm:component-uep`: `δ_Enc(ρ_i) = s_i^V(Enc)`. -/
theorem funcSepDist_compProj_eq_compSep {m n : ℕ} (Enc : V → (Fin n → F))
    {Vdecomp : Fin m → Submodule F V} (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) :
    funcSepDist Enc (compProj hV i) = compSep Enc hV i := rfl

end UEPDictionary

section SpanHelper

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

private lemma mem_span_basis_image_iff {k : ℕ} (B : Module.Basis (Fin k) F V)
    (S : Set (Fin k)) (v : V) :
    v ∈ Submodule.span F (B '' S) ↔ ∀ i : Fin k, i ∉ S → B.equivFun v i = 0 := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨s, hs, rfl⟩ i hi
      have hne : s ≠ i := fun h ↦ hi (h ▸ hs)
      simp [hne]
    · intro i _
      simp
    · intro x y _ _ hx hy i hi
      rw [map_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
    · intro c x _ hx i hi
      rw [map_smul, Pi.smul_apply, hx i hi, smul_zero]
  · intro hv
    have hsum : v = ∑ i : Fin k, B.equivFun v i • B i := by
      simp [Module.Basis.equivFun_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hv i hi, zero_smul]
      exact Submodule.zero_mem _

end SpanHelper

section KernelFormula

variable {F : Type*} [Field F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Relative minimum Hamming distance `d(C, D) = min { wt(c) : c ∈ C \ D }` in `ℕ∞`
(first relative generalized Hamming weight `M_1(C, D)`). -/
noncomputable def relMinDist {n : ℕ} (C D : TauCeti.LinearCode F (Fin n)) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ c ∈ C, c ∉ D ∧ (hammingNorm c : ℕ∞) = d }

/-- Unfolding lemma for `relMinDist`. -/
theorem relMinDist_def {n : ℕ} (C D : TauCeti.LinearCode F (Fin n)) :
    relMinDist C D = sInf { d : ℕ∞ | ∃ c ∈ C, c ∉ D ∧ (hammingNorm c : ℕ∞) = d } := rfl

/-- Characterization of `(d : ℕ∞) ≤ relMinDist C D`. -/
theorem le_relMinDist_iff {n : ℕ} (C D : TauCeti.LinearCode F (Fin n)) (d : ℕ) :
    (d : ℕ∞) ≤ relMinDist C D ↔ ∀ c ∈ C, c ∉ D → d ≤ hammingNorm c := by
  simp only [relMinDist_def, le_sInf_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h c hcC hcD
    exact Nat.cast_le.mp (h _ c hcC hcD rfl)
  · rintro h _ c hcC hcD rfl
    exact Nat.cast_le.mpr (h c hcC hcD)

/-- Upper bound on `relMinDist C D` from any codeword `c ∈ C \ D`. -/
theorem relMinDist_le_of_mem {n : ℕ} {C D : TauCeti.LinearCode F (Fin n)} {c : Fin n → F}
    (hcC : c ∈ C) (hcD : c ∉ D) :
    relMinDist C D ≤ hammingNorm c :=
  sInf_le ⟨c, hcC, hcD, rfl⟩

/-- Theorem `thm:kernel-formula`: for an injective linear encoding `Enc : V →ₗ[F] (Fin n → F)`
with image `C = LinearMap.range Enc` and a linear map `f : V →ₗ[F] (Fin l → F)`,
`δ_Enc(f) = d(C, Enc(ker f))`. -/
theorem funcSepDist_eq_relMinDist {n l : ℕ} {Enc : V →ₗ[F] (Fin n → F)} (hEnc : IsEncoding Enc)
    (f : V →ₗ[F] (Fin l → F)) :
    funcSepDist Enc f = relMinDist (LinearMap.range Enc) ((LinearMap.ker f).map Enc) := by
  apply le_antisymm
  · rw [relMinDist_def, le_sInf_iff]
    rintro _ ⟨c, ⟨w, rfl⟩, hcD, rfl⟩
    have hw_ker : w ∉ LinearMap.ker f := by
      intro hw
      exact hcD ⟨w, hw, rfl⟩
    have hfw : f w ≠ f 0 := by
      rw [map_zero, LinearMap.mem_ker] at *
      exact hw_ker
    have hle := funcSepDist_le_of_ne Enc f hfw
    rwa [map_zero, hammingDist_zero_right] at hle
  · rw [funcSepDist_def, le_sInf_iff]
    rintro _ ⟨u, v, huv, rfl⟩
    have hw_ker : u - v ∉ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact huv
    have hcC : Enc (u - v) ∈ LinearMap.range Enc := LinearMap.mem_range_self Enc (u - v)
    have hcD : Enc (u - v) ∉ (LinearMap.ker f).map Enc := by
      rintro ⟨z, hz, hzeq⟩
      have hweq : z = u - v := hEnc hzeq
      exact hw_ker (hweq ▸ hz)
    have hle := relMinDist_le_of_mem hcC hcD
    rw [map_sub] at hle
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
    exact hle

/-- Corollary `cor:linear-fcc-criterion`: a systematic linear encoding `Enc` is an `(f, t)`-FCC
if and only if `d(C, Enc(ker f)) ≥ 2t + 1`. -/
theorem isFunctionCorrectingCode_iff_relMinDist {k r l : ℕ} {E : Module.Basis (Fin k) F V}
    {Enc : V →ₗ[F] (Fin (k + r) → F)} (hEnc : IsEncoding Enc) (hSys : IsSystematic E Enc)
    (f : V →ₗ[F] (Fin l → F)) (t : ℕ) :
    IsFunctionCorrectingCode E f t Enc ↔
      ((2 * t + 1 : ℕ) : ℕ∞) ≤ relMinDist (LinearMap.range Enc) ((LinearMap.ker f).map Enc) := by
  rw [isFunctionCorrectingCode_iff, funcSepDist_eq_relMinDist hEnc f]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSys, h⟩⟩

/-- Theorem `thm:adapted-basis`: if `B = (b_0, ..., b_{k-1})` is a basis of `V` such that
`ker f = span { b_i | l ≤ i }`, then `δ_Enc(f) = ⨅ i : Fin l, s_i(G_B(Enc))` (and when
`l ≤ k`, `i : Fin l` corresponds to the first `l` basis vectors). -/
theorem funcSepDist_eq_iInf_matrixInputSep {k n l : ℕ} {Enc : V →ₗ[F] (Fin n → F)}
    (hEnc : IsEncoding Enc) (f : V →ₗ[F] (Fin l → F)) (B : Module.Basis (Fin k) F V)
    (hker : LinearMap.ker f = Submodule.span F (B '' { i : Fin k | l ≤ i.1 })) :
    funcSepDist Enc f = ⨅ (i : Fin k) (_ : i.1 < l), matrixInputSep (genMatrix B Enc) i := by
  have hmem_ker : ∀ v : V, v ∈ LinearMap.ker f ↔ ∀ i : Fin k, i.1 < l → B.equivFun v i = 0 := by
    intro v
    rw [hker, mem_span_basis_image_iff]
    simp only [Set.mem_ofPred_eq, not_le]
  rw [funcSepDist_eq_relMinDist hEnc f]
  apply le_antisymm
  · rw [le_iInf₂_iff]
    intro i hi
    rw [matrixInputSep_def, le_sInf_iff]
    rintro _ ⟨a, hai, rfl⟩
    let w : V := B.equivFun.symm a
    have hw_ker : w ∉ LinearMap.ker f := by
      rw [hmem_ker]
      push Not
      refine ⟨i, hi, ?_⟩
      simpa [w, Module.Basis.equivFun_apply, Finsupp.single_apply] using hai
    have hcC : Enc w ∈ LinearMap.range Enc := LinearMap.mem_range_self Enc w
    have hcD : Enc w ∉ (LinearMap.ker f).map Enc := by
      rintro ⟨z, hz, hzeq⟩
      exact hw_ker ((hEnc hzeq) ▸ hz)
    have hle := relMinDist_le_of_mem hcC hcD
    have hvec : Enc w = a ᵥ* genMatrix B Enc := by
      rw [← equivFun_vecMul_genMatrix B Enc w]
      congr 1
      ext j
      simp [w, Module.Basis.equivFun_apply, Finsupp.single_apply]
    rwa [hvec] at hle
  · rw [relMinDist_def, le_sInf_iff]
    rintro _ ⟨c, ⟨w, rfl⟩, hcD, rfl⟩
    have hw_ker : w ∉ LinearMap.ker f := fun hw ↦ hcD ⟨w, hw, rfl⟩
    rw [hmem_ker] at hw_ker
    push Not at hw_ker
    rcases hw_ker with ⟨i, hi, hwi⟩
    have hle := matrixInputSep_le_of_ne (genMatrix B Enc) hwi
    rw [equivFun_vecMul_genMatrix B Enc w] at hle
    exact iInf₂_le_of_le i hi hle

end KernelFormula

end

end Papers.arxiv_2608_29389
