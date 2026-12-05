module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
public import Papers.arxiv_2609_17280.TupleDefs
public import Papers.arxiv_2609_17280.Profiles
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Filtration argument for matrix-tuple and tensor stabilizer Lie algebras

Formalizes Steps 1–2 and Step 3 Claim 1 of the filtration upper bound on stabilizer Lie-algebra
dimensions: reduction of the third tensor factor to a matrix-tuple stabilizer, the column-space
filtration and telescoping sum, and the general profile bound on each filtration step, built on
Mathlib, TauCeti, and PaperLib under standard Lean axioms.

## Main declarations

* `finrank_stabLie_le_mul_add_tupleStabLie`.
* `tupleFiltration`, `tupleFiltration_def`, `mem_tupleFiltration_iff`, `tupleFiltration_zero`,
  `tupleFiltration_antitone`, `tupleFiltration_eq_bot_of_le`.
* `filtrationMap`, `filtrationMap_def`, `filtrationMap_apply`, `ker_filtrationMap_eq`,
  `finrank_tupleFiltration_eq_succ_add_range`, `finrank_tupleStabLie_eq_sum_range_filtrationMap`.
* `finrank_range_filtrationMap_le`.

## Source correspondence

Formalizes `arXiv:2609.17280v1`: Section 6 (`sec:filtration`, Steps 1–2 and Step 3 `claim:1`).

-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_17280

/-! ### Step 1: Reduce the third tensor factor -/

section StepOne

private lemma linearIndependent_slice_two_of_isConcise {n : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) : LinearIndependent ℂ (slice 2 T) := by
  let ℳ := sliceSpan 2 T
  have hdim : Module.finrank ℂ ℳ = n := (isConcise_iff.mp hT).2.2
  let s : Fin n → ℳ := fun p ↦ ⟨slice 2 T p, slice_mem_sliceSpan 2 T p⟩
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range s) := by
    rintro ⟨A, hA⟩ _
    have hmap : (Submodule.span ℂ (Set.range s)).map ℳ.subtype = ℳ := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact (sliceSpan_def 2 T).symm
    have hmem : A ∈ (Submodule.span ℂ (Set.range s)).map ℳ.subtype := by rwa [hmap]
    rcases hmem with ⟨⟨B, hB⟩, hBmem, hBA⟩
    have heq : (⟨B, hB⟩ : ℳ) = ⟨A, hA⟩ := Subtype.ext hBA
    rwa [← heq]
  let bS : Module.Basis (Fin n) ℂ ℳ :=
    basisOfTopLeSpanOfCardEqFinrank s hspan (by rw [hdim, Fintype.card_fin])
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcs : ∑ p : Fin n, c p • s p = 0 := Subtype.ext (by simpa [s] using hc)
  exact Fintype.linearIndependent_iff.mp bS.linearIndependent c (by simpa [bS] using hcs)

/-- For a concise tensor `T : CubeTensor n` and `d ≤ n`, projecting `stabLie T` onto the first `d`
rows of the third factor yields `dim 𝔤_T ≤ n * d + dim (tupleStabLie (M_0, ..., M_{d-1}))`. -/
theorem finrank_stabLie_le_mul_add_tupleStabLie {n d : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) (hd : d ≤ n) :
    Module.finrank ℂ (stabLie T) ≤
      n * d + Module.finrank ℂ (tupleStabLie (fun i : Fin d ↦ slice 2 T (Fin.castLE hd i))) := by
  set M : Fin d → Matrix (Fin n) (Fin n) ℂ := fun i ↦ slice 2 T (Fin.castLE hd i)
  let π : stabLie T →ₗ[ℂ] Matrix (Fin d) (Fin n) ℂ :=
    { toFun := fun X ↦ Matrix.of fun i j ↦ X.1 2 (Fin.castLE hd i) j
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
  let ψ : LinearMap.ker π →ₗ[ℂ] tupleStabLie M :=
    { toFun := fun X ↦
        ⟨(X.1.1 0, X.1.1 1), by
          rw [mem_tupleStabLie_iff]
          intro i
          have hslice := (mem_stabLie_iff_slice.mp X.1.2) (Fin.castLE hd i)
          have hker : ∀ j : Fin n, X.1.1 2 (Fin.castLE hd i) j = 0 := fun j ↦ by
            have h0 : π X.1 i j = 0 := by rw [LinearMap.mem_ker.mp X.2]; rfl
            exact h0
          have hsum : ∑ p : Fin n, X.1.1 2 (Fin.castLE hd i) p • slice 2 T p = 0 :=
            Finset.sum_eq_zero fun p _ ↦ by rw [hker p, zero_smul]
          simpa [M, hsum] using hslice⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h01 : X.1.1 0 = 0 ∧ X.1.1 1 = 0 := by
      have hpair : (X.1.1 0, X.1.1 1) = (0, 0) := congrArg Subtype.val hX
      exact Prod.mk.inj hpair
    have hli := linearIndependent_slice_two_of_isConcise hT
    have h2 : X.1.1 2 = 0 := by
      ext k p
      have hslice := (mem_stabLie_iff_slice.mp X.1.2) k
      rw [h01.1, h01.2, Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
        zero_add] at hslice
      exact (Fintype.linearIndependent_iff.mp hli (fun q ↦ X.1.1 2 k q) hslice) p
    apply Subtype.ext; apply Subtype.ext
    funext m
    fin_cases m
    · exact h01.1
    · exact h01.2
    · exact h2
  have hrk := LinearMap.finrank_range_add_finrank_ker π
  have hrange : Module.finrank ℂ (LinearMap.range π) ≤ n * d := by
    calc Module.finrank ℂ (LinearMap.range π)
        ≤ Module.finrank ℂ (Matrix (Fin d) (Fin n) ℂ) := Submodule.finrank_le _
      _ = d * n := by simp [Module.finrank_matrix]
      _ = n * d := Nat.mul_comm d n
  have hker_le : Module.finrank ℂ (LinearMap.ker π) ≤ Module.finrank ℂ (tupleStabLie M) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  omega

end StepOne

/-! ### Step 2: Filtration and telescoping sum -/

section StepTwo

variable {n d : ℕ}

private lemma finrank_eq_of_submodule_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P Q : Submodule ℂ V} (h : P = Q) : Module.finrank ℂ P = Module.finrank ℂ Q := by
  subst h; rfl

/-- The `k`-th step `F_k = {(X, Y) ∈ tupleStabLie M | X U_k = 0}` of the column-space filtration
on `tupleStabLie M`. -/
def tupleFiltration (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Submodule ℂ (tupleStabLie M) where
  carrier := {xy | ∀ v ∈ prefixColSpace M k, xy.1.1 *ᵥ v = 0}
  add_mem' ha hb v hv := by
    change (_ + _) *ᵥ v = 0
    rw [Matrix.add_mulVec, ha v hv, hb v hv, add_zero]
  zero_mem' v _ := by
    change (0 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = 0
    simp
  smul_mem' c x hx v hv := by
    change (c • x.1.1) *ᵥ v = 0
    rw [Matrix.smul_mulVec, hx v hv, smul_zero]

theorem tupleFiltration_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (tupleFiltration M k : Set (tupleStabLie M)) =
      {xy | ∀ v ∈ prefixColSpace M k, xy.1.1 *ᵥ v = 0} := by rfl

@[simp, grind =] theorem mem_tupleFiltration_iff {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {k : ℕ} {xy : tupleStabLie M} :
    xy ∈ tupleFiltration M k ↔ ∀ v ∈ prefixColSpace M k, xy.1.1 *ᵥ v = 0 := Iff.rfl

@[simp, grind =] theorem tupleFiltration_zero (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleFiltration M 0 = ⊤ := by
  rw [eq_top_iff]
  intro _ _
  rw [mem_tupleFiltration_iff, prefixColSpace_zero]
  intro v hv
  rw [Submodule.mem_bot] at hv
  rw [hv, Matrix.mulVec_zero]

/-- The filtration `k ↦ tupleFiltration M k` is antitone. -/
theorem tupleFiltration_antitone (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Antitone (tupleFiltration M) := fun _ _ h _ hxy v hv ↦
  hxy v (prefixColSpace_mono M h hv)

private lemma mul_eq_zero_of_mem_tupleFiltration {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {k : ℕ} {xy : tupleStabLie M} (hxy : xy ∈ tupleFiltration M k) {i : Fin d} (hi : i.1 < k) :
    xy.1.1 * M i = 0 := by
  ext a b
  have hmem : M i *ᵥ Pi.single b (1 : ℂ) ∈ colSpace (M i) := by
    rw [colSpace_def]; exact ⟨Pi.single b 1, rfl⟩
  have hcol : M i *ᵥ Pi.single b (1 : ℂ) ∈ prefixColSpace M k := by
    rw [prefixColSpace_def]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hmem)
  have h0 := congrFun (hxy (M i *ᵥ Pi.single b 1) hcol) a
  rw [Matrix.mulVec_mulVec] at h0
  simpa [Matrix.mulVec_single] using h0

private lemma mulVec_eq_zero_of_mem_prefixRowSpace {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    {k : ℕ} {xy : tupleStabLie M} (hxy : xy ∈ tupleFiltration M k) {w : Fin n → ℂ}
    (hw : w ∈ prefixRowSpace M k) : xy.1.2 *ᵥ w = 0 := by
  have hle : prefixRowSpace M k ≤ LinearMap.ker (Matrix.mulVecLin xy.1.2) := by
    rw [prefixRowSpace_def]
    refine iSup₂_le fun i hi ↦ ?_
    rw [rowSpace_def]
    rintro _ ⟨v, rfl⟩
    have hXM : xy.1.1 * M i = 0 := mul_eq_zero_of_mem_tupleFiltration hxy hi
    have hstab : xy.1.1 * M i + M i * xy.1.2ᵀ = 0 := (mem_tupleStabLie_iff.mp xy.2) i
    rw [hXM, zero_add] at hstab
    have htr : xy.1.2 * (M i)ᵀ = 0 := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hstab
    change xy.1.2 *ᵥ ((M i)ᵀ *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, htr, Matrix.zero_mulVec]
  exact hle hw

/-- If the columns and rows of `M` span `ℂ^n`, then `tupleFiltration M k = ⊥` for all `d ≤ k`. -/
theorem tupleFiltration_eq_bot_of_le (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤) (hrow : (⨆ i : Fin d, rowSpace (M i)) = ⊤)
    {k : ℕ} (hk : d ≤ k) : tupleFiltration M k = ⊥ := by
  rw [eq_bot_iff]
  intro xy hxy
  rw [Submodule.mem_bot]
  have hX : xy.1.1 = 0 := by
    ext a b
    have hv : (Pi.single b (1 : ℂ) : Fin n → ℂ) ∈ prefixColSpace M k := by
      rw [prefixColSpace_eq_iSup_of_le M hk, hcol]; trivial
    have h0 := congrFun (hxy (Pi.single b 1) hv) a
    simpa [Matrix.mulVec_single] using h0
  have hY : xy.1.2 = 0 := by
    ext a b
    have hw : (Pi.single b (1 : ℂ) : Fin n → ℂ) ∈ prefixRowSpace M k := by
      rw [prefixRowSpace_eq_iSup_of_le M hk, hrow]; trivial
    have h0 := congrFun (mulVec_eq_zero_of_mem_prefixRowSpace hxy hw) a
    simpa [Matrix.mulVec_single] using h0
  exact Subtype.ext (Prod.ext hX hY)

/-- The filtration step map `θ_k : F_k → ℂ^{n × n}`, `(X, Y) ↦ X * M k`. -/
def filtrationMap (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    tupleFiltration M k.1 →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun xy := xy.1.1.1 * M k
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

theorem filtrationMap_def (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    filtrationMap M k =
      { toFun := fun xy ↦ xy.1.1.1 * M k
        map_add' := fun _ _ ↦ Matrix.add_mul _ _ _
        map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ } := by rfl

@[simp, grind =] theorem filtrationMap_apply (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d)
    (xy : tupleFiltration M k.1) : filtrationMap M k xy = xy.1.1.1 * M k := by rfl

/-- The kernel of `filtrationMap M k` inside `tupleStabLie M` equals
`tupleFiltration M (k + 1)`. -/
theorem ker_filtrationMap_eq (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    (LinearMap.ker (filtrationMap M k)).map (tupleFiltration M k.1).subtype =
      tupleFiltration M (k.1 + 1) := by
  ext xy
  simp only [Submodule.mem_map, LinearMap.mem_ker, filtrationMap_apply, Submodule.coe_subtype,
    mem_tupleFiltration_iff]
  constructor
  · rintro ⟨⟨xy', hxy'⟩, hker, rfl⟩ v hv
    rw [prefixColSpace_succ] at hv
    have hle :
        prefixColSpace M k.1 ⊔ colSpace (M k) ≤ LinearMap.ker (Matrix.mulVecLin xy'.1.1) := by
      refine sup_le (fun u hu ↦ hxy' u hu) ?_
      rw [colSpace_def]
      rintro _ ⟨w, rfl⟩
      change xy'.1.1 *ᵥ (M k *ᵥ w) = 0
      rw [Matrix.mulVec_mulVec, hker, Matrix.zero_mulVec]
    exact hle hv
  · intro hxy
    have hk : xy ∈ tupleFiltration M k.1 := tupleFiltration_antitone M (Nat.le_succ k.1) hxy
    refine ⟨⟨xy, hk⟩, ?_, rfl⟩
    exact mul_eq_zero_of_mem_tupleFiltration hxy (Nat.lt_succ_self k.1)

/-- Rank-nullity on `filtrationMap M k`:
`finrank (F_k) = finrank (F_{k+1}) + finrank (range θ_k)`. -/
theorem finrank_tupleFiltration_eq_succ_add_range
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    Module.finrank ℂ (tupleFiltration M k.1) =
      Module.finrank ℂ (tupleFiltration M (k.1 + 1)) +
        Module.finrank ℂ (LinearMap.range (filtrationMap M k)) := by
  have hrk : Module.finrank ℂ (LinearMap.range (filtrationMap M k)) +
      Module.finrank ℂ (LinearMap.ker (filtrationMap M k)) =
      Module.finrank ℂ (tupleFiltration M k.1) := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker (filtrationMap M k))
    have heq := LinearEquiv.finrank_eq (filtrationMap M k).quotKerEquivRange
    omega
  have hker : Module.finrank ℂ (LinearMap.ker (filtrationMap M k)) =
      Module.finrank ℂ (tupleFiltration M (k.1 + 1)) := by
    rw [← ker_filtrationMap_eq M k]
    exact (Submodule.finrank_map_subtype_eq _ _).symm
  omega

private lemma finrank_tupleFiltration_telescoping (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∀ m : ℕ, m ≤ d →
      Module.finrank ℂ (tupleFiltration M 0) =
        Module.finrank ℂ (tupleFiltration M m) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 < m),
            Module.finrank ℂ (LinearMap.range (filtrationMap M k)) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hm
    have hm' : m < d := hm
    set j : Fin d := ⟨m, hm'⟩
    have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.1 < m + 1) =
        insert j (Finset.univ.filter (fun k : Fin d ↦ k.1 < m)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]
      omega
    have hj : j ∉ Finset.univ.filter (fun k : Fin d ↦ k.1 < m) := by simp [j]
    rw [hfilt, Finset.sum_insert hj]
    have hprev := ih (Nat.le_of_lt hm')
    have hstep := finrank_tupleFiltration_eq_succ_add_range M j
    change Module.finrank ℂ (tupleFiltration M m) =
      Module.finrank ℂ (tupleFiltration M (m + 1)) +
        Module.finrank ℂ (LinearMap.range (filtrationMap M j)) at hstep
    omega

/-- Telescoping sum for the column-space filtration: when the columns and rows of `M` span `ℂ^n`,
`dim (tupleStabLie M) = ∑ k, dim (range (filtrationMap M k))`. -/
theorem finrank_tupleStabLie_eq_sum_range_filtrationMap
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤)
    (hrow : (⨆ i : Fin d, rowSpace (M i)) = ⊤) :
    Module.finrank ℂ (tupleStabLie M) =
      ∑ k : Fin d, Module.finrank ℂ (LinearMap.range (filtrationMap M k)) := by
  have htel := finrank_tupleFiltration_telescoping M d le_rfl
  have huniv : Finset.univ.filter (fun k : Fin d ↦ k.1 < d) = Finset.univ := by
    ext k; simp
  rw [huniv, tupleFiltration_zero, finrank_top,
    tupleFiltration_eq_bot_of_le M hcol hrow le_rfl, finrank_bot, zero_add] at htel
  exact htel

end StepTwo

/-! ### Step 3, Claim 1: Profile bound on each filtration step -/

section ClaimOne

variable {n d : ℕ}

private lemma finrank_quot_comap_mulVecLin (U : Submodule ℂ (Fin n → ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ ((Fin n → ℂ) ⧸ U.comap (Matrix.mulVecLin A)) =
      Module.finrank ℂ (U ⊔ colSpace A : Submodule ℂ (Fin n → ℂ)) - Module.finrank ℂ U := by
  let f : (Fin n → ℂ) →ₗ[ℂ] ((Fin n → ℂ) ⧸ U) := U.mkQ.comp (Matrix.mulVecLin A)
  have hker_f : LinearMap.ker f = U.comap (Matrix.mulVecLin A) := by
    ext v; simp [f, Submodule.Quotient.mk_eq_zero]
  have hrange_f : LinearMap.range f = (colSpace A).map U.mkQ := by
    rw [colSpace_def, LinearMap.range_comp]
  let g : (U ⊔ colSpace A : Submodule ℂ (Fin n → ℂ)) →ₗ[ℂ] ((Fin n → ℂ) ⧸ U) :=
    U.mkQ.comp (U ⊔ colSpace A).subtype
  have hker_g : (LinearMap.ker g).map (U ⊔ colSpace A).subtype = U := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, g, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨_, hu, hvu⟩ ↦ hvu ▸ hu,
      fun hv ↦ ⟨⟨v, (le_sup_left : U ≤ U ⊔ colSpace A) hv⟩, hv, rfl⟩⟩
  have hrange_g : LinearMap.range g = (colSpace A).map U.mkQ := by
    ext q
    simp only [LinearMap.mem_range, Submodule.mem_map, g, LinearMap.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      simp [Submodule.Quotient.mk_eq_zero, hu]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, (le_sup_right : colSpace A ≤ U ⊔ colSpace A) hw⟩, rfl⟩
  have hrank_g := LinearMap.finrank_range_add_finrank_ker g
  have hfin_ker_g : Module.finrank ℂ (LinearMap.ker g) = Module.finrank ℂ U := by
    calc Module.finrank ℂ (LinearMap.ker g)
        = Module.finrank ℂ ((LinearMap.ker g).map (U ⊔ colSpace A).subtype) :=
          (Submodule.finrank_map_subtype_eq _ _).symm
      _ = Module.finrank ℂ U := finrank_eq_of_submodule_eq hker_g
  have hfin_quot : Module.finrank ℂ ((Fin n → ℂ) ⧸ U.comap (Matrix.mulVecLin A)) =
      Module.finrank ℂ (LinearMap.range f) := by
    rw [← hker_f]; exact LinearEquiv.finrank_eq f.quotKerEquivRange
  rw [hfin_quot, hrange_f, ← hrange_g]
  omega

/-- Profile bound on each filtration step: for every matrix tuple `M` and step `k : Fin d`,
`dim (range (filtrationMap M k)) ≤ rowProfile M k * colProfile M k`. -/
theorem finrank_range_filtrationMap_le (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    Module.finrank ℂ (LinearMap.range (filtrationMap M k)) ≤
      rowProfile M k * colProfile M k := by
  let U := prefixColSpace M k.1
  let V := prefixRowSpace M k.1
  let P : Submodule ℂ (Fin n → ℂ) := U.comap (Matrix.mulVecLin (M k))
  let Q : Submodule ℂ (Fin n → ℂ) := V.comap (Matrix.mulVecLin (M k)ᵀ)
  have hdimP : Module.finrank ℂ ((Fin n → ℂ) ⧸ P) = colProfile M k := by
    rw [finrank_quot_comap_mulVecLin U (M k), colProfile_def,
      finrank_eq_of_submodule_eq (prefixColSpace_succ M k)]
  have hdimQ : Module.finrank ℂ ((Fin n → ℂ) ⧸ Q) = rowProfile M k := by
    rw [finrank_quot_comap_mulVecLin V (M k)ᵀ, rowProfile_def, ← rowSpace_eq_colSpace_transpose,
      finrank_eq_of_submodule_eq (prefixRowSpace_succ M k)]
  have hvanishP : ∀ N : LinearMap.range (filtrationMap M k), ∀ v ∈ P, N.1 *ᵥ v = 0 := by
    rintro ⟨_, xy, rfl⟩ v hv
    change (xy.1.1.1 * M k) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec]
    exact xy.2 (M k *ᵥ v) hv
  have hvanishQ : ∀ N : LinearMap.range (filtrationMap M k), ∀ w ∈ Q, N.1ᵀ *ᵥ w = 0 := by
    rintro ⟨_, xy, rfl⟩ w hw
    have hstab : xy.1.1.1 * M k + M k * xy.1.1.2ᵀ = 0 := (mem_tupleStabLie_iff.mp xy.1.2) k
    have hneg : xy.1.1.1 * M k = -(M k * xy.1.1.2ᵀ) := eq_neg_of_add_eq_zero_left hstab
    change (xy.1.1.1 * M k)ᵀ *ᵥ w = 0
    rw [hneg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    have hw' : (M k)ᵀ *ᵥ w ∈ prefixRowSpace M k.1 := hw
    rw [mulVec_eq_zero_of_mem_prefixRowSpace xy.2 hw', neg_zero]
  let rowForm (N : LinearMap.range (filtrationMap M k)) (w : Fin n → ℂ) :
      (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ w ⬝ᵥ (N.1 *ᵥ v)
      map_add' := fun v₁ v₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c v ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
  have hrowForm_ker (N : LinearMap.range (filtrationMap M k)) (w : Fin n → ℂ) :
      P ≤ LinearMap.ker (rowForm N w) := fun v hv ↦ by
    change w ⬝ᵥ (N.1 *ᵥ v) = 0
    rw [hvanishP N v hv, dotProduct_zero]
  let toDual (N : LinearMap.range (filtrationMap M k)) :
      (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ ((Fin n → ℂ) ⧸ P) :=
    { toFun := fun w ↦ P.liftQ (rowForm N w) (hrowForm_ker N w)
      map_add' := fun w₁ w₂ ↦ by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H v => simp [rowForm, add_dotProduct]
      map_smul' := fun c w ↦ by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H v => simp [rowForm, smul_dotProduct] }
  have htoDual_ker (N : LinearMap.range (filtrationMap M k)) :
      Q ≤ LinearMap.ker (toDual N) := fun w hw ↦ by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change w ⬝ᵥ (N.1 *ᵥ v) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hvanishQ N w hw,
        zero_dotProduct]
  let Φ : LinearMap.range (filtrationMap M k) →ₗ[ℂ]
      (((Fin n → ℂ) ⧸ Q) →ₗ[ℂ] Module.Dual ℂ ((Fin n → ℂ) ⧸ P)) :=
    { toFun := fun N ↦ Q.liftQ (toDual N) (htoDual_ker N)
      map_add' := fun N₁ N₂ ↦ by
        apply LinearMap.ext; intro qw; apply LinearMap.ext; intro qp
        induction qw using Submodule.Quotient.induction_on with
        | H w =>
          induction qp using Submodule.Quotient.induction_on with
          | H v =>
            change w ⬝ᵥ ((N₁.1 + N₂.1) *ᵥ v) = w ⬝ᵥ (N₁.1 *ᵥ v) + w ⬝ᵥ (N₂.1 *ᵥ v)
            rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c N ↦ by
        apply LinearMap.ext; intro qw; apply LinearMap.ext; intro qp
        induction qw using Submodule.Quotient.induction_on with
        | H w =>
          induction qp using Submodule.Quotient.induction_on with
          | H v =>
            change w ⬝ᵥ ((c • N.1) *ᵥ v) = c * (w ⬝ᵥ (N.1 *ᵥ v))
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro N hN
    apply Subtype.ext
    ext i j
    have h0 : Φ N (Q.mkQ (Pi.single i (1 : ℂ))) (P.mkQ (Pi.single j (1 : ℂ))) = 0 := by
      rw [hN]; rfl
    change (Pi.single i (1 : ℂ) : Fin n → ℂ) ⬝ᵥ (N.1 *ᵥ Pi.single j (1 : ℂ)) = 0 at h0
    simpa [Matrix.mulVec_single, dotProduct_single] using h0
  calc Module.finrank ℂ (LinearMap.range (filtrationMap M k))
      ≤ Module.finrank ℂ (((Fin n → ℂ) ⧸ Q) →ₗ[ℂ] Module.Dual ℂ ((Fin n → ℂ) ⧸ P)) :=
        LinearMap.finrank_le_finrank_of_injective hΦ_inj
    _ = Module.finrank ℂ ((Fin n → ℂ) ⧸ Q) *
          Module.finrank ℂ (Module.Dual ℂ ((Fin n → ℂ) ⧸ P)) :=
        Module.finrank_linearMap ℂ ℂ _ _
    _ = Module.finrank ℂ ((Fin n → ℂ) ⧸ Q) * Module.finrank ℂ ((Fin n → ℂ) ⧸ P) := by
        rw [Subspace.dual_finrank_eq]
    _ = rowProfile M k * colProfile M k := by rw [hdimQ, hdimP]

end ClaimOne

end Papers.arxiv_2609_17280
