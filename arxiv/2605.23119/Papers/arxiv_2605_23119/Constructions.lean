module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.CombinationEAQECC
public import Papers.arxiv_2605_23119.QuadraticCodes
public import TauCeti.InformationTheory.Coding.InformationSet
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Explicit EAQECC-Ne Constructions from Equivalent QECCs and Additive Codes

Formalization of Sections 4.1 and 4.3 of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with
imperfect ebits* (`arXiv:2605.23119v1`).

## Main declarations

- `Papers.arxiv_2605_23119.finrank_add_finrank_hermitianDual`,
  `Papers.arxiv_2605_23119.finrank_add_finrank_additiveAltDual`,
  `Papers.arxiv_2605_23119.hermitianDual_hermitianDual`,
  `Papers.arxiv_2605_23119.additiveAltDual_additiveAltDual`: dimension and double-duality laws for
  Hermitian and trace-alternating duals.
- `Papers.arxiv_2605_23119.lemma_3_pure_qecc_of_hermitian_selfOrthogonal`,
  `Papers.arxiv_2605_23119.lemma_3_punctured_equiv_eaqecc`: Lemma 3,
  constructing an `[[N, N - 2u, d]]_q` QECC from a Hermitian self-orthogonal `[N, u]_{q^2}` code
  and puncturing on an information-set subset of size `c` (`0 < c ≤ u`) to obtain a
  puncturing-equivalent `[[N - c, N - 2u, d_{ea}; c]]_q` EAQECC with `d_{ea} ≥ d`.
- `Papers.arxiv_2605_23119.theorem_6_combining_additive_codes`,
  `theorem_6_combining_additive_codes_eaqeccNe`: Theorem 6, combining `C = (n, q^l)_{q^2}`, `C'
  = (n, q^{2k})_{q^2}`, and
  `E = (m, q^{2k}, d_2)_{q^2}` (`Disjoint C C'`, `C ⊔ C' ≤ C^{⊥_a}`, `(G' | E)` ACD) into an
  EAQECC-Ne of parameters `[[n + m, k, d_{ea}; c]]_q` with `c = n + m - l - k` and
  `d_{ea} ≥ d_1 + d_2`.

## Source correspondence

Corresponds to `Construction_of_EAQECCs_with_imperfect_ebits.tex`:
- Section 4.1 (`\label{prop:equiv}`, lines 460–477):
  `lemma_3_pure_qecc_of_hermitian_selfOrthogonal`, `lemma_3_punctured_equiv_eaqecc`.
- Section 4.3 (`\label{thm:combining}`, lines 505–551):
  `theorem_6_combining_additive_codes`, `theorem_6_combining_additive_codes_eaqeccNe`.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Hermitian and Trace-Alternating Duality Helpers -/

section DualityHelpers

variable {F K : Type*} [Field F] [Finite F] [Field K] [Finite K] [Algebra F K]

/-- Dimension identity `dim_K D + dim_K D^{⊥_h} = |J|` for any `K`-linear code `D ≤ J → K`. -/
theorem finrank_add_finrank_hermitianDual {J : Type*} [Fintype J]
    (D : Submodule K (J → K)) :
    Module.finrank K D + Module.finrank K (hermitianDual F K D) = Fintype.card J := by
  rw [hermitianDual_def]
  exact RingEquiv.finrank_add_finrank_galoisDual (quadConj F K).toRingEquiv D

/-- Double-duality `(D^{⊥_h})^{⊥_h} = D` when `[K : F] = 2`. -/
theorem hermitianDual_hermitianDual (hdeg : Module.finrank F K = 2) {J : Type*} [Fintype J]
    (D : Submodule K (J → K)) :
    hermitianDual F K (hermitianDual F K D) = D := by
  rw [hermitianDual_def, hermitianDual_def]
  exact RingEquiv.galoisDual_galoisDual (quadConj F K).toRingEquiv
    (quadConj_quadConj F K hdeg) D

/-- Skew-symmetry `⟪v, u⟫_a = -⟪u, v⟫_a` of the trace-alternating inner product. -/
theorem traceAlternatingInner_neg_swap (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (u v : J → K) :
    traceAlternatingInner F K β v u = -traceAlternatingInner F K β u v := by
  let e := phiLinearEquiv F K hdeg hβ J
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  change traceAlternatingInner F K β (phiMap F K β y) (phiMap F K β x) =
    -traceAlternatingInner F K β (phiMap F K β x) (phiMap F K β y)
  rw [traceAlternatingInner_phiMap F K hdeg hβ, traceAlternatingInner_phiMap F K hdeg hβ]
  exact symplecticInner_neg_swap x y

private lemma traceAlternatingInner_zero_right {β : K} {J : Type*} [Fintype J] (u : J → K) :
    traceAlternatingInner F K β u 0 = 0 := by
  rw [traceAlternatingInner_def, hermitianInner_def]
  simp

/-- Dimension identity `dim_F C + dim_F C^{⊥_a} = 2 |J|` for any `F`-linear additive code
`C ≤ J → K`. -/
theorem finrank_add_finrank_additiveAltDual (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    Module.finrank F C + Module.finrank F (additiveAltDual F K β C) = 2 * Fintype.card J := by
  let e := phiLinearEquiv F K hdeg hβ J
  let S : Submodule F (SymplecticSpace F J) := C.comap e.toLinearMap
  have hS : S.map e.toLinearMap = C := Submodule.map_comap_eq_of_surjective e.surjective C
  have hdual : (symplecticDual S).map e.toLinearMap = additiveAltDual F K β C := by
    rw [map_symplecticDual_phiLinearEquiv F K hdeg hβ S, hS]
  have h1 := LinearEquiv.finrank_map_eq e S
  have h2 := LinearEquiv.finrank_map_eq e (symplecticDual S)
  rw [hS] at h1
  rw [hdual] at h2
  rw [h1, h2]
  exact finrank_add_finrank_symplecticDual S

/-- Double-duality `(C^{⊥_a})^{⊥_a} = C` when `[K : F] = 2` and `β^2 - β̄^2 ≠ 0`. -/
theorem additiveAltDual_additiveAltDual (hdeg : Module.finrank F K = 2) {β : K}
    (hβ : β ^ 2 - (quadConj F K β) ^ 2 ≠ 0) {J : Type*} [Fintype J]
    (C : Submodule F (J → K)) :
    additiveAltDual F K β (additiveAltDual F K β C) = C := by
  have hle : C ≤ additiveAltDual F K β (additiveAltDual F K β C) := by
    intro u hu
    rw [mem_additiveAltDual_iff]
    intro v hv
    have hvu : traceAlternatingInner F K β u v = 0 :=
      (mem_additiveAltDual_iff F K β C v).mp hv u hu
    obtain ⟨x, hx⟩ := (phiLinearEquiv F K hdeg hβ J).surjective u
    obtain ⟨y, hy⟩ := (phiLinearEquiv F K hdeg hβ J).surjective v
    rw [← hx, ← hy] at hvu ⊢
    change traceAlternatingInner F K β (phiMap F K β x) (phiMap F K β y) = 0 at hvu
    change traceAlternatingInner F K β (phiMap F K β y) (phiMap F K β x) = 0
    rw [traceAlternatingInner_phiMap F K hdeg hβ] at hvu ⊢
    rw [symplecticInner_neg_swap, hvu, neg_zero]
  have hdim1 := finrank_add_finrank_additiveAltDual hdeg hβ C
  have hdim2 := finrank_add_finrank_additiveAltDual hdeg hβ (additiveAltDual F K β C)
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

end DualityHelpers

/-! ### 2. Lemma 3: Construction from Equivalent QECCs (Section 4.1) -/

section Lemma3

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- **Lemma 3 (Part 1)** (`arXiv:2605.23119v1`, Section 4.1): any
Hermitian self-orthogonal `[N, u]_{q^2}` linear code `C ≤ J → K` (`[K : F] = 2`, `2u < N`)
stabilizes a QECC of dimension `q^{N - 2u}` whose quantum distance is at least the dual distance
`d = d(C^{⊥_h})`, with equality when `C` is pure (`∀ x ∈ C, x ≠ 0 → d < hammingNorm x`). -/
theorem lemma_3_pure_qecc_of_hermitian_selfOrthogonal {K J : Type*} [Field K] [Finite K]
    [DecidableEq K] [Algebra F K] [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2) {βK : K}
    (hβK : βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0)
    (C : Submodule K (J → K))
    (hso : C ≤ hermitianDual F K C)
    {u : ℕ} (hu : Module.finrank K C = u)
    (h2u : 2 * u < Fintype.card J) :
    ∃ 𝒮 : Subgroup (Matrix.quditPauliGroup α β J),
      (∀ U ∈ 𝒮, ∀ V ∈ 𝒮, Commute U V) ∧
      Disjoint 𝒮 (Subgroup.center (Matrix.quditPauliGroup α β J)) ∧
      Nat.card 𝒮 = Nat.card F ^ (2 * u) ∧
      Module.finrank ℂ (stabilizerCodeSpace 𝒮) = Nat.card F ^ (Fintype.card J - 2 * u) ∧
      Set.hammingMinDist (hermitianDual F K C : Set (J → K)) ≤ stabilizerDistance hαβ 𝒮 ∧
      ((∀ x ∈ C, x ≠ 0 →
          Set.hammingMinDist (hermitianDual F K C : Set (J → K)) < hammingNorm x) →
        stabilizerDistance hαβ 𝒮 = Set.hammingMinDist (hermitianDual F K C : Set (J → K))) := by
  classical
  let e := phiLinearEquiv F K hdeg hβK J
  let S : Submodule F (SymplecticSpace F J) := (C.restrictScalars F).comap e.toLinearMap
  have hS_map : S.map e.toLinearMap = C.restrictScalars F :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  have hS_iso : IsSymplecticIsotropic S := by
    rw [isSymplecticIsotropic_iff]
    intro x hx y hy
    have hxy : e y ∈ hermitianDual F K C := hso hy
    have htr : traceAlternatingInner F K βK (e x) (e y) = 0 := by
      rw [traceAlternatingInner_def, (mem_hermitianDual_iff F K C (e y)).mp hxy (e x) hx,
        mul_zero, map_zero]
    change traceAlternatingInner F K βK (phiMap F K βK x) (phiMap F K βK y) = 0 at htr
    rwa [traceAlternatingInner_phiMap F K hdeg hβK] at htr
  have hdimS : Module.finrank F S = 2 * u := by
    rw [← LinearEquiv.finrank_map_eq e S, hS_map]
    have hmul := (Module.finrank_mul_finrank F K C).symm
    change Module.finrank F (C.restrictScalars F) = _ at hmul
    rw [hmul, hdeg, hu]
  have htr_iso : ∀ x ∈ S.restrictScalars (ZMod p),
      ∀ y ∈ S.restrictScalars (ZMod p), traceSymplecticInner p x y = 0 := by
    intro x hx y hy
    rw [traceSymplecticInner_def, isSymplecticIsotropic_iff.mp hS_iso x hx y hy, map_zero]
  obtain ⟨𝒮, hcomm, hfree, htau, _⟩ :=
    exists_abelian_pauli_lift hαβ (S.restrictScalars (ZMod p)) htr_iso
  have htau' : pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) =
      (S : Set (SymplecticSpace F J)) := htau
  have hcard : Nat.card 𝒮 = Nat.card F ^ (2 * u) :=
    card_pauliSubgroup_of_pauliTau_eq hαβ 𝒮 hfree S htau' hdimS
  obtain ⟨_, hfin, _, _⟩ :=
    theorem_1_stabilizer_code hαβ 𝒮 hcomm hfree hcard (by omega)
  have hdual_map : (symplecticDual S).map e.toLinearMap =
      (hermitianDual F K C).restrictScalars F := by
    rw [map_symplecticDual_phiLinearEquiv F K hdeg hβK S, hS_map,
      ← hermitianDual_eq_additiveAltDual F K hβK C]
  have hle_dist : Set.hammingMinDist (hermitianDual F K C : Set (J → K)) ≤
      stabilizerDistance hαβ 𝒮 := by
    refine le_stabilizerDistance_of_forall hαβ 𝒮
      (logicalErrorWeights_nonempty_of_finrank_lt hαβ 𝒮 S htau' (by omega))
      fun U hU_cent hU_not ↦ ?_
    have hU_dual : pauliTau hαβ U ∈ symplecticDual S := by
      rwa [← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S htau']
    have hU_notS : pauliTau hαβ U ∉ S := by
      rwa [← SetLike.mem_coe, ← htau']
    let w : J → K := e (pauliTau hαβ U)
    have hw_dual : w ∈ hermitianDual F K C := by
      have hw' : w ∈ (symplecticDual S).map e.toLinearMap := ⟨pauliTau hαβ U, hU_dual, rfl⟩
      rwa [hdual_map, Submodule.restrictScalars_mem] at hw'
    have hw_notC : w ∉ C := fun hwC ↦ hU_notS (by simpa [w, S] using hwC)
    have hw_ne : w ≠ 0 := fun hw0 ↦ hw_notC (hw0 ▸ C.zero_mem)
    have hwt_eq : pauliWeight hαβ U = hammingNorm w := by
      rw [pauliWeight_def, ← hammingNorm_phiMap F K hdeg hβK (pauliTau hαβ U)]
      rfl
    rw [hwt_eq]
    exact Set.hammingMinDist_le_hammingNorm (hermitianDual F K C).zero_mem hw_dual hw_ne
  refine ⟨𝒮, hcomm, hfree, hcard, hfin, hle_dist, fun hpure ↦ le_antisymm ?_ hle_dist⟩
  have hdual_ne : (hermitianDual F K C).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hdim_dual := finrank_add_finrank_hermitianDual (F := F) C
    have h0 : Module.finrank K (hermitianDual F K C) = 0 := by
      have : hermitianDual F K C = ⊥ := Submodule.toAddSubgroup_injective hbot
      rw [this, finrank_bot]
    omega
  obtain ⟨w, hw_dual, hw_ne, hw_min⟩ := Set.exists_hammingNorm_eq_hammingMinDist hdual_ne
  have hw_notC : w ∉ C := fun hwC ↦ LT.lt.ne (hpure w hwC hw_ne) hw_min.symm
  let x : SymplecticSpace F J := e.symm w
  have hx_dual : x ∈ symplecticDual S := by
    have hw' : e x ∈ (symplecticDual S).map e.toLinearMap := by
      rw [LinearEquiv.apply_symm_apply, hdual_map, Submodule.restrictScalars_mem]
      exact hw_dual
    obtain ⟨y, hy, hyx⟩ := hw'
    exact e.injective hyx ▸ hy
  have hx_notS : x ∉ S := fun hxS ↦ hw_notC (by
    have : e x ∈ C := hxS
    simpa [x] using this)
  let U : Matrix.quditPauliGroup α β J := pauliLiftGroupElem (α := α) (β := β) x
  have hU_tau : pauliTau hαβ U = x := pauliTau_pauliLiftGroupElem hαβ x
  have hU_cent : U ∈ pauliCentralizer 𝒮 := by
    rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮 S htau', hU_tau]
    exact hx_dual
  have hU_not : pauliTau hαβ U ∉ pauliTau hαβ '' (𝒮 : Set (Matrix.quditPauliGroup α β J)) := by
    rw [htau', hU_tau]
    exact hx_notS
  have hle := stabilizerDistance_le_of_mem hαβ 𝒮 hU_cent hU_not
  rw [pauliWeight_def, hU_tau, ← hammingNorm_phiMap F K hdeg hβK x] at hle
  have hex : phiMap F K βK x = w := by
    change e x = w
    exact e.apply_symm_apply w
  rwa [hex, hw_min] at hle

/-- **Lemma 3 (Part 2)** (`arXiv:2605.23119v1`, Section 4.1): puncturing a
Hermitian self-orthogonal `[N, u]_{q^2}` code `C ≤ J → K` (`2u < N`) on a `c`-element subset `T`
of an information set (`0 < c ≤ u`) yields a punctured code `C' = puncture C {j | j ∉ T}` of
dimension `u` with Hermitian radical of dimension `u - c`, which EA-stabilizes a
`[[N - c, N - 2u, d_{ea}; c]]_q` EAQECC with `d_{ea} ≥ d(C^{⊥_h})` that is puncturing-equivalent
on `Fin c` to the original `[[N, N - 2u, d]]_q` stabilizer code. -/
theorem lemma_3_punctured_equiv_eaqecc {K J : Type*} [Field K] [Finite K]
    [DecidableEq K] [Algebra F K] [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2) {βK : K}
    (hβK : βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0)
    (C : Submodule K (J → K))
    (hso : C ≤ hermitianDual F K C)
    {u c : ℕ} (hu : Module.finrank K C = u)
    (h2u : 2 * u < Fintype.card J)
    (hc_pos : 0 < c) (hc_le : c ≤ u) :
    ∃ (T : Finset J)
      (𝒮_orig : Subgroup (Matrix.quditPauliGroup α β ({j : J // j ∉ T} ⊕ Fin c)))
      (𝒮' : Subgroup (Matrix.quditPauliGroup α β {j : J // j ∉ T}))
      (S' : Submodule F (SymplecticSpace F {j : J // j ∉ T}))
      (𝒮'_ext : Subgroup (Matrix.quditPauliGroup α β ({j : J // j ∉ T} ⊕ Fin c))),
      T.card = c ∧
      Module.finrank K (TauCeti.puncture C {j : J | j ∉ T}) = u ∧
      Module.finrank K (hermitianRadical F K (TauCeti.puncture C {j : J | j ∉ T})) = u - c ∧
      (∀ U ∈ 𝒮_orig, ∀ V ∈ 𝒮_orig, Commute U V) ∧
      Disjoint 𝒮_orig (Subgroup.center (Matrix.quditPauliGroup α β ({j : J // j ∉ T} ⊕ Fin c))) ∧
      (pauliTau hαβ '' (𝒮' : Set (Matrix.quditPauliGroup α β {j : J // j ∉ T})) =
        (S' : Set (SymplecticSpace F {j : J // j ∉ T}))) ∧
      Module.finrank F (symplecticRadical S') = 2 * (u - c) ∧
      Module.finrank F S' = 2 * (u - c) + 2 * c ∧
      IsPuncturingEquivalent hαβ 𝒮_orig 𝒮' ∧
      stabilizerDistance hαβ 𝒮_orig ≤ eaStabilizerDistance hαβ 𝒮' ∧
      Set.hammingMinDist (hermitianDual F K C : Set (J → K)) ≤ eaStabilizerDistance hαβ 𝒮' ∧
      (∀ U ∈ 𝒮'_ext, ∀ V ∈ 𝒮'_ext, Commute U V) ∧
      Disjoint 𝒮'_ext (Subgroup.center (Matrix.quditPauliGroup α β ({j : J // j ∉ T} ⊕ Fin c))) ∧
      Module.finrank ℂ (stabilizerCodeSpace 𝒮'_ext) = Nat.card F ^ (Fintype.card J - 2 * u) ∧
      IsPuncturingEquivalent hαβ 𝒮'_ext 𝒮' := by
  classical
  obtain ⟨I₀, -, hI₀⟩ := TauCeti.exists_isInformationSet C
  let s₀ : Finset J := Finset.univ.filter (· ∈ I₀)
  have hs₀_coe : (s₀ : Set J) = I₀ := by ext j; simp [s₀]
  have hs₀_card : s₀.card = u := by
    have hnc := hI₀.ncard_eq_finrank
    rw [hu, ← hs₀_coe, Set.ncard_coe_finset] at hnc
    exact hnc
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (s := s₀) (n := c) (by omega)
  have hT_I₀ : ∀ t ∈ T, t ∈ I₀ := fun t ht ↦ by
    have := hT_sub ht
    simpa [s₀] using this
  let S_set : Set J := {j : J | j ∉ T}
  let J' := {j : J // j ∉ T}
  have hJ'_eq : J' = ↥S_set := rfl
  let C' : Submodule K (J' → K) := TauCeti.puncture C S_set
  have hT_surj : ∀ z : T → K, ∃ x ∈ C, ∀ t : T, x t.1 = z t := by
    intro z
    let z₀ : I₀ → K := fun i ↦ if hi : i.1 ∈ T then z ⟨i.1, hi⟩ else 0
    obtain ⟨x, hx⟩ := hI₀.surjective z₀
    refine ⟨x.1, x.2, fun t ↦ ?_⟩
    have h := congrFun hx ⟨t.1, hT_I₀ t.1 t.2⟩
    simpa [z₀, t.2] using h
  have hS_inj : ∀ x ∈ C, (∀ j : J', x j.1 = 0) → x = 0 := by
    intro x hx hxS
    ext j
    by_cases hj : j ∈ T
    · obtain ⟨y, hyC, hyT⟩ := hT_surj (fun t : T ↦ if t.1 = j then 1 else 0)
      have horth := (mem_hermitianDual_iff F K C x).mp (hso hx) y hyC
      rw [hermitianInner_def] at horth
      have hsum : ∑ k : J, y k * quadConj F K (x k) = quadConj F K (x j) := by
        rw [Finset.sum_eq_single j]
        · have hyj := hyT ⟨j, hj⟩
          simp only [↓reduceIte] at hyj
          rw [hyj, one_mul]
        · intro k _ hkj
          by_cases hkT : k ∈ T
          · have hyk := hyT ⟨k, hkT⟩
            simp only [hkj, ↓reduceIte] at hyk
            rw [hyk, zero_mul]
          · rw [hxS ⟨k, hkT⟩, map_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hsum] at horth
      exact (quadConj F K).injective (horth.trans (map_zero _).symm)
    · exact hxS ⟨j, hj⟩
  have hdimC' : Module.finrank K C' = u := by
    change Module.finrank K (TauCeti.puncture C S_set) = u
    rw [TauCeti.finrank_puncture_eq C S_set hS_inj, hu]
  let extZero : (J' → K) →ₗ[K] (J → K) :=
    { toFun := fun w j ↦ if hj : j ∈ T then 0 else w ⟨j, hj⟩
      map_add' := fun w₁ w₂ ↦ by ext j; by_cases hj : j ∈ T <;> simp [hj]
      map_smul' := fun r w ↦ by ext j; by_cases hj : j ∈ T <;> simp [hj] }
  have hextZero_mem_dual :
      ∀ w : J' → K, w ∈ hermitianDual F K C' ↔ extZero w ∈ hermitianDual F K C := by
    intro w
    have hsum_eq : ∀ (x : J → K),
        ∑ j : J, x j * quadConj F K (extZero w j) =
          ∑ j : J', x j.1 * quadConj F K (w j) := fun x ↦ by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (· ∉ T)) (Finset.filter_subset _ _)]
      · refine Finset.sum_bij (fun (j : J) (hj : j ∈ Finset.univ.filter (· ∉ T)) ↦
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J'))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
          (fun j hj ↦ ?_)
        have hj_not : j ∉ T := (Finset.mem_filter.mp hj).2
        simp [extZero, hj_not]
      · intro j _ hj_not
        have hjT : j ∈ T := by simpa using hj_not
        simp [extZero, hjT]
    rw [mem_hermitianDual_iff, mem_hermitianDual_iff]
    constructor
    · intro hw x hx
      rw [hermitianInner_def, hsum_eq x]
      have hxC' : (fun j : J' ↦ x j.1) ∈ C' := TauCeti.mem_puncture.mpr ⟨x, hx, fun _ ↦ rfl⟩
      rw [← hermitianInner_def]
      exact hw _ hxC'
    · intro hw y hy
      obtain ⟨x, hx, hxy⟩ := TauCeti.mem_puncture.mp hy
      have h0 := hw x hx
      rw [hermitianInner_def] at h0 ⊢
      rw [← h0, hsum_eq x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hxy j]
  let resT : C →ₗ[K] (T → K) :=
    { toFun := fun x t ↦ x.1 t.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hresT_surj : Function.Surjective resT := by
    intro z
    obtain ⟨x, hx, hxz⟩ := hT_surj z
    exact ⟨⟨x, hx⟩, funext hxz⟩
  have hker_dim : Module.finrank K (LinearMap.ker resT) = u - c := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resT
    rw [LinearMap.range_eq_top.mpr hresT_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hT_card, hu] at hrn
    omega
  let toRad : LinearMap.ker resT →ₗ[K] hermitianRadical F K C' :=
    { toFun := fun x ↦ ⟨fun j : J' ↦ x.1.1 j.1, by
        rw [mem_hermitianRadical_iff]
        refine ⟨TauCeti.mem_puncture.mpr ⟨x.1.1, x.1.2, fun _ ↦ rfl⟩,
          (hextZero_mem_dual _).mpr ?_⟩
        have heq : extZero (fun j : J' ↦ x.1.1 j.1) = x.1.1 := by
          ext j
          by_cases hj : j ∈ T
          · have h0 : x.1.1 j = 0 := congrFun x.2 ⟨j, hj⟩
            simp [extZero, hj, h0]
          · simp [extZero, hj]
        rw [heq]
        exact hso x.1.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htoRad_bij : Function.Bijective toRad := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · apply Subtype.ext
      apply Subtype.ext
      apply sub_eq_zero.mp
      refine hS_inj (x.1.1 - y.1.1) (C.sub_mem x.1.2 y.1.2) fun j ↦ ?_
      have hj := congrFun (congrArg Subtype.val hxy) j
      exact sub_eq_zero.mpr hj
    · obtain ⟨hwC', hwDual⟩ := (mem_hermitianRadical_iff F K C' w).mp hw
      obtain ⟨x, hxC, hxw⟩ := TauCeti.mem_puncture.mp hwC'
      have hxT : ∀ t : T, x t.1 = 0 := by
        intro t
        obtain ⟨y, hyC, hyT⟩ := hT_surj (fun s : T ↦ if s = t then 1 else 0)
        have h1 := (mem_hermitianDual_iff F K C x).mp (hso hxC) y hyC
        have h2 := (mem_hermitianDual_iff F K C (extZero w)).mp
          ((hextZero_mem_dual w).mp hwDual) y hyC
        rw [hermitianInner_def] at h1 h2
        have hdiff : ∑ j : J, y j * quadConj F K (x j - extZero w j) = 0 := by
          simp_rw [map_sub, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
        have hsumT : ∑ j : J, y j * quadConj F K (x j - extZero w j) = quadConj F K (x t.1) := by
          rw [Finset.sum_eq_single t.1]
          · have hyt := hyT t
            simp only [↓reduceIte] at hyt
            simp [extZero, t.2, hyt]
          · intro j _ hjt
            by_cases hjT : j ∈ T
            · have hyj := hyT ⟨j, hjT⟩
              have hne : (⟨j, hjT⟩ : T) ≠ t := fun h ↦ hjt (congrArg Subtype.val h)
              simp only [hne, ↓reduceIte] at hyj
              rw [hyj, zero_mul]
            · have hxj := hxw ⟨j, hjT⟩
              simp [extZero, hjT, hxj]
          · intro h; exact (h (Finset.mem_univ t.1)).elim
        rw [hsumT] at hdiff
        exact (quadConj F K).injective (hdiff.trans (map_zero _).symm)
      refine ⟨⟨⟨x, hxC⟩, funext hxT⟩, Subtype.ext (funext hxw)⟩
  have hrad_dim : Module.finrank K (hermitianRadical F K C') = u - c := by
    rw [← (LinearEquiv.ofBijective toRad htoRad_bij).finrank_eq, hker_dim]
  let bT : Fin c ≃ T := (Finset.equivFinOfCardEq hT_card).symm
  let e : J' ⊕ Fin c ≃ J :=
    { toFun := Sum.elim Subtype.val (fun i ↦ (bT i).1)
      invFun := fun j ↦ if hj : j ∈ T then Sum.inr (bT.symm ⟨j, hj⟩) else Sum.inl ⟨j, hj⟩
      left_inv := fun u ↦ by
        rcases u with j | i
        · simp [j.2]
        · simp [(bT i).2]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ T <;> simp [hj] }
  let eK := phiLinearEquiv F K hdeg hβK J'
  let eK_big := phiLinearEquiv F K hdeg hβK (J' ⊕ Fin c)
  let S' : Submodule F (SymplecticSpace F J') := (C'.restrictScalars F).comap eK.toLinearMap
  have hS'_map : S'.map eK.toLinearMap = C'.restrictScalars F :=
    Submodule.map_comap_eq_of_surjective eK.surjective _
  have hS'_rad : (symplecticRadical S').map eK.toLinearMap =
      (hermitianRadical F K C').restrictScalars F := by
    rw [symplecticRadical_def, Submodule.map_inf _ eK.injective,
      map_symplecticDual_phiLinearEquiv F K hdeg hβK S', hS'_map,
      ← hermitianDual_eq_additiveAltDual F K hβK C', hermitianRadical_def]
    rfl
  have hl' : Module.finrank F (symplecticRadical S') = 2 * (u - c) := by
    rw [← LinearEquiv.finrank_map_eq eK (symplecticRadical S'), hS'_rad]
    have hmul := (Module.finrank_mul_finrank F K (hermitianRadical F K C')).symm
    change Module.finrank F ((hermitianRadical F K C').restrictScalars F) = _ at hmul
    rw [hmul, hdeg, hrad_dim]
  have hdimS' : Module.finrank F S' = 2 * (u - c) + 2 * c := by
    rw [← LinearEquiv.finrank_map_eq eK S', hS'_map]
    have hmul := (Module.finrank_mul_finrank F K C').symm
    change Module.finrank F (C'.restrictScalars F) = _ at hmul
    rw [hmul, hdeg, hdimC']
    omega
  let 𝒮' : Subgroup (Matrix.quditPauliGroup α β J') :=
    pauliTauComap hαβ (S'.restrictScalars (ZMod p))
  have htau' : pauliTau hαβ '' (𝒮' : Set (Matrix.quditPauliGroup α β J')) =
      (S' : Set (SymplecticSpace F J')) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, 𝒮', mem_pauliTauComap_iff,
      Submodule.restrictScalars_mem]
    exact ⟨fun ⟨y, hx, hEq⟩ ↦ hEq ▸ hx,
      fun hx ↦ ⟨pauliLiftGroupElem (α := α) (β := β) x,
        by rw [pauliTau_pauliLiftGroupElem hαβ x]; exact hx,
        pauliTau_pauliLiftGroupElem hαβ x⟩⟩
  let C_big : Submodule K (J' ⊕ Fin c → K) :=
    C.comap (LinearEquiv.funCongrLeft K K e.symm).toLinearMap
  have hC_big_so : C_big ≤ hermitianDual F K C_big := by
    intro x hx
    rw [mem_hermitianDual_iff]
    intro y hy
    have h0 := (mem_hermitianDual_iff F K C (x ∘ e.symm)).mp (hso hx) (y ∘ e.symm) hy
    rw [hermitianInner_def] at h0 ⊢
    rw [← h0]
    exact Fintype.sum_equiv e _ _ fun z ↦ by
      have hz : e.symm (e z) = z := e.symm_apply_apply z
      simp [hz]
  let S_orig : Submodule F (SymplecticSpace F (J' ⊕ Fin c)) :=
    (C_big.restrictScalars F).comap eK_big.toLinearMap
  have hS_orig_map : S_orig.map eK_big.toLinearMap = C_big.restrictScalars F :=
    Submodule.map_comap_eq_of_surjective eK_big.surjective _
  have hS_orig_iso : IsSymplecticIsotropic S_orig := by
    rw [isSymplecticIsotropic_iff]
    intro x hx y hy
    have hxy := (mem_hermitianDual_iff F K C_big (eK_big y)).mp (hC_big_so hy) (eK_big x) hx
    have htr : traceAlternatingInner F K βK (eK_big x) (eK_big y) = 0 := by
      rw [traceAlternatingInner_def, hxy, mul_zero, map_zero]
    change traceAlternatingInner F K βK (phiMap F K βK x) (phiMap F K βK y) = 0 at htr
    rwa [traceAlternatingInner_phiMap F K hdeg hβK] at htr
  have htr_orig : ∀ x ∈ S_orig.restrictScalars (ZMod p),
      ∀ y ∈ S_orig.restrictScalars (ZMod p), traceSymplecticInner p x y = 0 := by
    intro x hx y hy
    rw [traceSymplecticInner_def, isSymplecticIsotropic_iff.mp hS_orig_iso x hx y hy, map_zero]
  obtain ⟨𝒮_orig, hcomm_orig, hfree_orig, htau_orig, _⟩ :=
    exists_abelian_pauli_lift hαβ (S_orig.restrictScalars (ZMod p)) htr_orig
  have htau_orig' : pauliTau hαβ '' (𝒮_orig : Set (Matrix.quditPauliGroup α β (J' ⊕ Fin c))) =
      (S_orig : Set (SymplecticSpace F (J' ⊕ Fin c))) := htau_orig
  have hpunct : IsPuncturingEquivalent hαβ 𝒮_orig 𝒮' := by
    rw [isPuncturingEquivalent_iff, htau_orig', htau']
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzC : (eK_big z) ∘ e.symm ∈ C := hz
      change eK (punctureSymplecticSpace F J' (Fin c) z) ∈ C'
      refine TauCeti.mem_puncture.mpr ⟨(eK_big z) ∘ e.symm, hzC, fun j ↦ ?_⟩
      have hej : e.symm j.1 = Sum.inl j := e.injective (e.apply_symm_apply j.1)
      simp [hej, eK, eK_big, phiLinearEquiv_apply, phiMap_def]
    · intro hx
      have hxC' : eK x ∈ C' := hx
      obtain ⟨y, hyC, hyx⟩ := TauCeti.mem_puncture.mp hxC'
      let y_big : J' ⊕ Fin c → K := y ∘ e
      have hy_big : y_big ∈ C_big := by
        change y_big ∘ e.symm ∈ C
        have : y_big ∘ e.symm = y := funext fun j ↦ by simp [y_big]
        rwa [this]
      let z : SymplecticSpace F (J' ⊕ Fin c) := eK_big.symm y_big
      have hz_mem : z ∈ S_orig := by
        change eK_big z ∈ C_big
        simpa [z] using hy_big
      refine ⟨z, hz_mem, ?_⟩
      apply eK.injective
      ext j
      have hez : eK_big z (Sum.inl j) = y_big (Sum.inl j) :=
        congrFun (eK_big.apply_symm_apply y_big) (Sum.inl j)
      have he_inl : e (Sum.inl j) = j.1 := rfl
      calc
        eK (punctureSymplecticSpace F J' (Fin c) z) j
            = eK_big z (Sum.inl j) := by
              simp [eK, eK_big, phiLinearEquiv_apply, phiMap_def]
        _ = y j.1 := by simpa [y_big, he_inl] using hez
        _ = eK x j := hyx j
  have hcard_J' : Fintype.card J' = Fintype.card J - c := by
    have hsum : Fintype.card J' + Fintype.card (Fin c) = Fintype.card J := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr e
    rw [Fintype.card_fin] at hsum
    omega
  obtain ⟨𝒮'_ext, _, hcomm_ext, hfree_ext, _, _, _, hfin_ext, hpunct_ext, _⟩ :=
    theorem_2_eaqecc hαβ 𝒮' S' htau' hl' hdimS'
  have hfin_ext' : Module.finrank ℂ (stabilizerCodeSpace 𝒮'_ext) =
      Nat.card F ^ (Fintype.card J - 2 * u) := by
    rw [hfin_ext, hcard_J']
    congr 1
    omega
  have hdim_orig : Module.finrank F S_orig = 2 * u := by
    rw [← LinearEquiv.finrank_map_eq eK_big S_orig, hS_orig_map]
    have hmul := (Module.finrank_mul_finrank F K C_big).symm
    change Module.finrank F (C_big.restrictScalars F) = _ at hmul
    rw [hmul, hdeg]
    have hC_big_dim : Module.finrank K C_big = u := by
      have hmap : C_big.map (LinearEquiv.funCongrLeft K K e.symm).toLinearMap = C :=
        Submodule.map_comap_eq_of_surjective (LinearEquiv.funCongrLeft K K e.symm).surjective C
      rw [← LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft K K e.symm) C_big, hmap, hu]
    rw [hC_big_dim]
  have hdist_orig_le : stabilizerDistance hαβ 𝒮_orig ≤ eaStabilizerDistance hαβ 𝒮' := by
    obtain ⟨_, _, _, _, _, hAI_tau, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮' S' htau'
    have hlt' : Module.finrank F S' + Module.finrank F (symplecticRadical S') <
        2 * Fintype.card J' := by omega
    obtain ⟨U, hU_cent, hU_not, hU_wt⟩ := exists_min_eaLogicalError hαβ 𝒮'
      (eaLogicalErrorWeights_nonempty_of_radical_lt hαβ 𝒮' S' htau' hlt')
    have hU_dual : pauliTau hαβ U ∈ symplecticDual S' := by
      rwa [← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮' S' htau']
    have hU_not_rad : pauliTau hαβ U ∉ symplecticRadical S' := by
      rwa [← SetLike.mem_coe, ← hAI_tau]
    let w : J' → K := eK (pauliTau hαβ U)
    have hdual'_map : (symplecticDual S').map eK.toLinearMap =
        (hermitianDual F K C').restrictScalars F := by
      rw [map_symplecticDual_phiLinearEquiv F K hdeg hβK S', hS'_map,
        ← hermitianDual_eq_additiveAltDual F K hβK C']
    have hw_dual : w ∈ hermitianDual F K C' := by
      have : w ∈ (symplecticDual S').map eK.toLinearMap := ⟨pauliTau hαβ U, hU_dual, rfl⟩
      rwa [hdual'_map, Submodule.restrictScalars_mem] at this
    have hw_not_rad : w ∉ hermitianRadical F K C' := by
      intro hw_rad
      apply hU_not_rad
      have : w ∈ (symplecticRadical S').map eK.toLinearMap := by
        rw [hS'_rad, Submodule.restrictScalars_mem]
        exact hw_rad
      obtain ⟨y, hy, hyw⟩ := this
      exact eK.injective hyw ▸ hy
    let w_big : J' ⊕ Fin c → K := fun z ↦ (extZero w) (e z)
    have hw_big_dual : w_big ∈ hermitianDual F K C_big := by
      rw [mem_hermitianDual_iff]
      intro y hy
      have h0 := (mem_hermitianDual_iff F K C (extZero w)).mp
        ((hextZero_mem_dual w).mp hw_dual) (y ∘ e.symm) hy
      rw [hermitianInner_def] at h0 ⊢
      rw [← h0]
      exact Fintype.sum_equiv e _ _ fun z ↦ by
        have hz : e.symm (e z) = z := e.symm_apply_apply z
        simp [w_big, hz]
    have hw_big_notC : w_big ∉ C_big := by
      intro hwC
      apply hw_not_rad
      rw [mem_hermitianRadical_iff]
      refine ⟨?_, hw_dual⟩
      refine TauCeti.mem_puncture.mpr ⟨w_big ∘ e.symm, hwC, fun j ↦ ?_⟩
      have hej : e.symm j.1 = Sum.inl j := e.injective (e.apply_symm_apply j.1)
      have he_inl : e (Sum.inl j) = j.1 := rfl
      have hj_not : j.1 ∉ T := j.2
      simp [hej, w_big, he_inl, extZero, hj_not]
    let x_big : SymplecticSpace F (J' ⊕ Fin c) := eK_big.symm w_big
    have hdual_big_map : (symplecticDual S_orig).map eK_big.toLinearMap =
        (hermitianDual F K C_big).restrictScalars F := by
      rw [map_symplecticDual_phiLinearEquiv F K hdeg hβK S_orig, hS_orig_map,
        ← hermitianDual_eq_additiveAltDual F K hβK C_big]
    have hx_big_dual : x_big ∈ symplecticDual S_orig := by
      have : eK_big x_big ∈ (symplecticDual S_orig).map eK_big.toLinearMap := by
        rw [eK_big.apply_symm_apply, hdual_big_map, Submodule.restrictScalars_mem]
        exact hw_big_dual
      obtain ⟨y, hy, hyx⟩ := this
      exact eK_big.injective hyx ▸ hy
    have hx_big_notS : x_big ∉ S_orig := by
      intro hxS
      apply hw_big_notC
      have : eK_big x_big ∈ C_big := hxS
      simpa [x_big] using this
    let U_big : Matrix.quditPauliGroup α β (J' ⊕ Fin c) := pauliLiftGroupElem x_big
    have hU_big_tau : pauliTau hαβ U_big = x_big := pauliTau_pauliLiftGroupElem hαβ x_big
    have hU_big_cent : U_big ∈ pauliCentralizer 𝒮_orig := by
      rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮_orig S_orig htau_orig', hU_big_tau]
      exact hx_big_dual
    have hU_big_not : pauliTau hαβ U_big ∉
        pauliTau hαβ '' (𝒮_orig : Set (Matrix.quditPauliGroup α β (J' ⊕ Fin c))) := by
      rw [htau_orig', hU_big_tau]
      exact hx_big_notS
    have hle := stabilizerDistance_le_of_mem hαβ 𝒮_orig hU_big_cent hU_big_not
    have hwt_big : pauliWeight hαβ U_big = hammingNorm w_big := by
      rw [pauliWeight_def, hU_big_tau, ← hammingNorm_phiMap F K hdeg hβK x_big]
      have : phiMap F K βK x_big = w_big := eK_big.apply_symm_apply w_big
      rw [this]
    have hwt_U : pauliWeight hαβ U = hammingNorm w := by
      rw [pauliWeight_def, ← hammingNorm_phiMap F K hdeg hβK (pauliTau hαβ U)]
      rfl
    have hnorm_eq : hammingNorm w_big = hammingNorm w := by
      have h1 : hammingNorm w_big = hammingNorm (extZero w) := by
        simp only [hammingNorm]
        exact Finset.card_bij (fun z _ ↦ e z)
          (fun z hz ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz)
          (fun z₁ _ z₂ _ h ↦ e.injective h)
          (fun j hj ↦ ⟨e.symm j, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa [w_big] using hj, e.apply_symm_apply j⟩)
      have h2 : hammingNorm (extZero w) = hammingNorm w := by
        simp only [hammingNorm]
        refine Finset.card_bij (fun j hj ↦ ⟨j, fun hjT ↦ by
            have hne := (Finset.mem_filter.mp hj).2
            have h0 : extZero w j = 0 := by simp [extZero, hjT]
            exact hne h0⟩)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hjT : j ∈ T
            · simp [extZero, hjT] at hj
            · simpa [extZero, hjT] using hj)
          (fun j₁ _ j₂ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa [extZero, j.2] using hj, Subtype.ext rfl⟩)
      exact h1.trans h2
    rw [← hU_wt, hwt_U, ← hnorm_eq, ← hwt_big]
    exact hle
  have hdual_le_orig : Set.hammingMinDist (hermitianDual F K C : Set (J → K)) ≤
      stabilizerDistance hαβ 𝒮_orig := by
    have hdim_orig' : Module.finrank F S_orig = 2 * u := hdim_orig
    have hlt_orig : Module.finrank F S_orig < Fintype.card (J' ⊕ Fin c) := by
      rw [hdim_orig', Fintype.card_sum, hcard_J', Fintype.card_fin]
      omega
    refine le_stabilizerDistance_of_forall hαβ 𝒮_orig
      (logicalErrorWeights_nonempty_of_finrank_lt hαβ 𝒮_orig S_orig htau_orig' hlt_orig)
      fun U hU_cent hU_not ↦ ?_
    have hU_dual : pauliTau hαβ U ∈ symplecticDual S_orig := by
      rwa [← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮_orig S_orig htau_orig']
    have hU_notS : pauliTau hαβ U ∉ S_orig := by
      rwa [← SetLike.mem_coe, ← htau_orig']
    let w_big : J' ⊕ Fin c → K := eK_big (pauliTau hαβ U)
    have hdual_big_map : (symplecticDual S_orig).map eK_big.toLinearMap =
        (hermitianDual F K C_big).restrictScalars F := by
      rw [map_symplecticDual_phiLinearEquiv F K hdeg hβK S_orig, hS_orig_map,
        ← hermitianDual_eq_additiveAltDual F K hβK C_big]
    have hw_big_dual : w_big ∈ hermitianDual F K C_big := by
      have : w_big ∈ (symplecticDual S_orig).map eK_big.toLinearMap :=
        ⟨pauliTau hαβ U, hU_dual, rfl⟩
      rwa [hdual_big_map, Submodule.restrictScalars_mem] at this
    have hw_big_notC : w_big ∉ C_big := fun hwC ↦ hU_notS (by simpa [w_big, S_orig] using hwC)
    let w : J → K := w_big ∘ e.symm
    have hw_dual : w ∈ hermitianDual F K C := by
      rw [mem_hermitianDual_iff]
      intro y hy
      have hy_big : y ∘ e ∈ C_big := by
        change (y ∘ e) ∘ e.symm ∈ C
        have : (y ∘ e) ∘ e.symm = y := funext fun j ↦ by simp
        rwa [this]
      have h0 := (mem_hermitianDual_iff F K C_big w_big).mp hw_big_dual (y ∘ e) hy_big
      rw [hermitianInner_def] at h0 ⊢
      rw [← h0]
      symm
      exact Fintype.sum_equiv e _ _ fun z ↦ by
        have hz : e.symm (e z) = z := e.symm_apply_apply z
        simp [w, hz]
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hw_big_notC
      have : w_big = 0 := funext fun z ↦ by
        have := congrFun hw0 (e z)
        simpa [w] using this
      rw [this]
      exact C_big.zero_mem
    have hwt_eq : pauliWeight hαβ U = hammingNorm w := by
      rw [pauliWeight_def, ← hammingNorm_phiMap F K hdeg hβK (pauliTau hαβ U)]
      change hammingNorm w_big = hammingNorm w
      simp only [hammingNorm]
      refine Finset.card_bij (fun z _ ↦ e z)
        (fun z hz ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          simpa [w] using hz)
        (fun z₁ _ z₂ _ h ↦ e.injective h)
        (fun j hj ↦ ⟨e.symm j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [w] using hj, e.apply_symm_apply j⟩)
    rw [hwt_eq]
    exact Set.hammingMinDist_le_hammingNorm (hermitianDual F K C).zero_mem hw_dual hw_ne
  exact ⟨T, 𝒮_orig, 𝒮', S', 𝒮'_ext, hT_card, hdimC', hrad_dim, hcomm_orig, hfree_orig,
    htau', hl', hdimS', hpunct, hdist_orig_le, hdual_le_orig.trans hdist_orig_le,
    hcomm_ext, hfree_ext, hfin_ext', hpunct_ext⟩

end Lemma3

/-! ### 3. Theorem 6: Combining Additive Codes (Section 4.3) -/

section Theorem6

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- **Combining Additive Codes** (`arXiv:2605.23119v1`, Section 4.3, Theorem 6): given `F`-bases
`G` of `C = (n, q^l)_{q^2}`, `G'` of
`C' = (n, q^{2k})_{q^2}`, and `EMat` of `E = (m, q^{2k}, d_2)_{q^2}` with `Disjoint C C'`
(so `D = C ⊔ C'` has `F`-dimension `l + 2k` and minimum distance `d_1`), `D ≤ C^{⊥_a}`, and the
block-paired code `M_e = span_F {(G'_i | E_i)}` being ACD, the dual `M^{⊥_a}` of
`M = span_F {(G | 0), (G' | E)}` EA-stabilizes a `[[n + m, k, d_{ea}; c]]_q` EAQECC with
`c = n + m - l - k` and `d_{ea} ≥ d_1 + d_2`. -/
theorem theorem_6_combining_additive_codes {K J₁ J₂ : Type*} [Field K] [Finite K] [DecidableEq K]
    [Algebra F K] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2) {βK : K}
    (hβK : βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0)
    {l k : ℕ}
    (C C' : Submodule F (J₁ → K)) (E : Submodule F (J₂ → K))
    (G : Fin l → (J₁ → K)) (hG_li : LinearIndependent F G)
    (hG_span : Submodule.span F (Set.range G) = C)
    (G' : Fin (2 * k) → (J₁ → K)) (hG'_li : LinearIndependent F G')
    (hG'_span : Submodule.span F (Set.range G') = C')
    (EMat : Fin (2 * k) → (J₂ → K)) (hE_li : LinearIndependent F EMat)
    (hE_span : Submodule.span F (Set.range EMat) = E)
    (hdisj : Disjoint C C')
    (hso : C ⊔ C' ≤ additiveAltDual F K βK C)
    (hacd : IsAltComplementaryDual F K βK
      (Submodule.span F (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i)))) :
    l + k ≤ Fintype.card J₁ ∧
    ∃ (𝒮_ea : Subgroup (Matrix.quditPauliGroup α β (J₁ ⊕ J₂)))
      (S_ea : Submodule F (SymplecticSpace F (J₁ ⊕ J₂))),
      S_ea =
        (additiveAltDual F K βK
          (Submodule.span F (Set.range fun i : Fin l ↦ Sum.elim (G i) 0) ⊔
            Submodule.span F (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i)))).comap
          (phiLinearEquiv F K hdeg hβK (J₁ ⊕ J₂)).toLinearMap ∧
      (pauliTau hαβ '' (𝒮_ea : Set (Matrix.quditPauliGroup α β (J₁ ⊕ J₂))) =
        (S_ea : Set (SymplecticSpace F (J₁ ⊕ J₂)))) ∧
      Module.finrank F (symplecticRadical S_ea) = l ∧
      Module.finrank F S_ea = l + 2 * (Fintype.card J₁ + Fintype.card J₂ - l - k) ∧
      (Fintype.card J₁ + Fintype.card J₂ - l - k) + l ≤ Fintype.card (J₁ ⊕ J₂) ∧
      (∀ U ∈ pauliCentralizer 𝒮_ea,
        pauliTau hαβ U ∉
          pauliTau hαβ '' ((𝒮_ea ⊓ pauliCentralizer 𝒮_ea :
            Subgroup (Matrix.quditPauliGroup α β (J₁ ⊕ J₂))) :
            Set (Matrix.quditPauliGroup α β (J₁ ⊕ J₂))) →
        Set.hammingMinDist ((C ⊔ C' : Submodule F (J₁ → K)) : Set (J₁ → K)) +
          Set.hammingMinDist (E : Set (J₂ → K)) ≤ pauliWeight hαβ U) ∧
      (1 ≤ k →
        Set.hammingMinDist ((C ⊔ C' : Submodule F (J₁ → K)) : Set (J₁ → K)) +
          Set.hammingMinDist (E : Set (J₂ → K)) ≤ eaStabilizerDistance hαβ 𝒮_ea) := by
  classical
  have hdimC : Module.finrank F C = l := by
    rw [← hG_span, finrank_span_eq_card hG_li, Fintype.card_fin]
  have hdimC' : Module.finrank F C' = 2 * k := by
    rw [← hG'_span, finrank_span_eq_card hG'_li, Fintype.card_fin]
  have hdimD : Module.finrank F ↥(C ⊔ C') = l + 2 * k := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq C C'
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hdimC, hdimC'] at hadd
    exact hadd
  have hlk_le : l + k ≤ Fintype.card J₁ := by
    have hdual := finrank_add_finrank_additiveAltDual hdeg hβK C
    have hmono : Module.finrank F ↥(C ⊔ C') ≤ Module.finrank F (additiveAltDual F K βK C) :=
      Submodule.finrank_mono hso
    omega
  let rowG : Fin l → (J₁ ⊕ J₂ → K) := fun i ↦ Sum.elim (G i) 0
  let rowGE : Fin (2 * k) → (J₁ ⊕ J₂ → K) := fun i ↦ Sum.elim (G' i) (EMat i)
  let M₀ : Submodule F (J₁ ⊕ J₂ → K) := Submodule.span F (Set.range rowG)
  let Mₑ : Submodule F (J₁ ⊕ J₂ → K) := Submodule.span F (Set.range rowGE)
  let M : Submodule F (J₁ ⊕ J₂ → K) := M₀ ⊔ Mₑ
  have hrowG_li : LinearIndependent F rowG := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha1 : ∑ i : Fin l, a i • G i = 0 := by
      ext j
      have := congrFun ha (Sum.inl j)
      simpa [rowG] using this
    exact Fintype.linearIndependent_iff.mp hG_li a ha1
  have hrowGE_li : LinearIndependent F rowGE := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    have hb1 : ∑ i : Fin (2 * k), b i • G' i = 0 := by
      ext j
      have := congrFun hb (Sum.inl j)
      simpa [rowGE] using this
    exact Fintype.linearIndependent_iff.mp hG'_li b hb1
  have hdimM₀ : Module.finrank F M₀ = l := by
    rw [finrank_span_eq_card hrowG_li, Fintype.card_fin]
  have hdimMₑ : Module.finrank F Mₑ = 2 * k := by
    rw [finrank_span_eq_card hrowGE_li, Fintype.card_fin]
  have hdisj_M : Disjoint M₀ Mₑ := by
    rw [Submodule.disjoint_def]
    intro w hw₀ hwₑ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hw₀
    obtain ⟨b, hb⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hwₑ
    have hleft : ∑ i : Fin l, a i • G i = ∑ i : Fin (2 * k), b i • G' i := by
      ext j
      have := congrFun hb (Sum.inl j)
      simpa [rowG, rowGE] using this.symm
    have hmemC : ∑ i : Fin l, a i • G i ∈ C := by
      rw [← hG_span]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmemC' : ∑ i : Fin l, a i • G i ∈ C' := by
      rw [hleft, ← hG'_span]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 : ∑ i : Fin l, a i • G i = 0 := Submodule.disjoint_def.mp hdisj _ hmemC hmemC'
    have ha0 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.mp hG_li a h0
    simp [ha0]
  have hdimM : Module.finrank F M = l + 2 * k := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq M₀ Mₑ
    rw [disjoint_iff.mp hdisj_M, finrank_bot, add_zero, hdimM₀, hdimMₑ] at hadd
    exact hadd
  have htr_sum : ∀ (u₁ v₁ : J₁ → K) (u₂ v₂ : J₂ → K),
      traceAlternatingInner F K βK (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) =
        traceAlternatingInner F K βK u₁ v₁ + traceAlternatingInner F K βK u₂ v₂ := by
    intro u₁ v₁ u₂ v₂
    simp only [traceAlternatingInner_def, hermitianInner_def, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, mul_add, map_add]
  have hM₀_orth : M₀ ≤ additiveAltDual F K βK M := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_additiveAltDual_iff]
    intro w hw
    obtain ⟨w₀, hw₀, wₑ, hwₑ, rfl⟩ := Submodule.mem_sup.mp hw
    have horth₀ : traceAlternatingInner F K βK w₀ (rowG i) = 0 := by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hw₀
      have hsum : ∑ i' : Fin l, a i' • rowG i' = Sum.elim (∑ i' : Fin l, a i' • G i') 0 := by
        ext z; rcases z with j | j <;> simp [rowG]
      rw [hsum, htr_sum, traceAlternatingInner_zero_right, add_zero]
      have h1 : ∑ i' : Fin l, a i' • G i' ∈ C ⊔ C' := Submodule.mem_sup_left (by
        rw [← hG_span]
        exact Submodule.sum_mem _ fun i' _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩))
      have h2 : G i ∈ C := by
        rw [← hG_span]; exact Submodule.subset_span ⟨i, rfl⟩
      rw [traceAlternatingInner_neg_swap hdeg hβK, neg_eq_zero]
      exact (mem_additiveAltDual_iff F K βK C _).mp (hso h1) (G i) h2
    have horthₑ : traceAlternatingInner F K βK wₑ (rowG i) = 0 := by
      obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hwₑ
      have hsum : ∑ i' : Fin (2 * k), b i' • rowGE i' =
          Sum.elim (∑ i' : Fin (2 * k), b i' • G' i') (∑ i' : Fin (2 * k), b i' • EMat i') := by
        ext z; rcases z with j | j <;> simp [rowGE]
      rw [hsum, htr_sum, traceAlternatingInner_zero_right, add_zero]
      have h1 : ∑ i' : Fin (2 * k), b i' • G' i' ∈ C ⊔ C' := Submodule.mem_sup_right (by
        rw [← hG'_span]
        exact Submodule.sum_mem _ fun i' _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩))
      have h2 : G i ∈ C := by
        rw [← hG_span]; exact Submodule.subset_span ⟨i, rfl⟩
      rw [traceAlternatingInner_neg_swap hdeg hβK, neg_eq_zero]
      exact (mem_additiveAltDual_iff F K βK C _).mp (hso h1) (G i) h2
    have hbil : (traceAlternatingBilinForm F K βK (J₁ ⊕ J₂)) (w₀ + wₑ) (rowG i) = 0 := by
      rw [map_add]
      change traceAlternatingInner F K βK w₀ (rowG i) + traceAlternatingInner F K βK wₑ (rowG i) = 0
      rw [horth₀, horthₑ, add_zero]
    exact hbil
  have hradM : additiveAltRadical F K βK M = M₀ := by
    apply le_antisymm
    · intro w hw
      obtain ⟨hwM, hwDual⟩ := (mem_additiveAltRadical_iff F K βK M w).mp hw
      obtain ⟨w₀, hw₀, wₑ, hwₑ, rfl⟩ := Submodule.mem_sup.mp hwM
      have hwₑ_dual : wₑ ∈ additiveAltDual F K βK Mₑ := by
        rw [mem_additiveAltDual_iff]
        intro u hu
        have huM : u ∈ M := Submodule.mem_sup_right hu
        have h1 : traceAlternatingInner F K βK u (w₀ + wₑ) = 0 :=
          (mem_additiveAltDual_iff F K βK M (w₀ + wₑ)).mp hwDual u huM
        have h2 : traceAlternatingInner F K βK u w₀ = 0 :=
          (mem_additiveAltDual_iff F K βK M w₀).mp (hM₀_orth hw₀) u huM
        have hbil : (traceAlternatingBilinForm F K βK (J₁ ⊕ J₂)) u (w₀ + wₑ) = 0 := h1
        rw [map_add] at hbil
        change traceAlternatingInner F K βK u w₀ + traceAlternatingInner F K βK u wₑ = 0 at hbil
        rwa [h2, zero_add] at hbil
      have hwₑ0 : wₑ = 0 := Submodule.disjoint_def.mp hacd wₑ hwₑ hwₑ_dual
      rwa [hwₑ0, add_zero]
    · rw [additiveAltRadical_def]
      exact le_inf (fun _ hx ↦ Submodule.mem_sup_left hx) hM₀_orth
  let eJ := phiLinearEquiv F K hdeg hβK (J₁ ⊕ J₂)
  let M_dual : Submodule F (J₁ ⊕ J₂ → K) := additiveAltDual F K βK M
  let S_ea : Submodule F (SymplecticSpace F (J₁ ⊕ J₂)) := M_dual.comap eJ.toLinearMap
  have hS_ea_map : S_ea.map eJ.toLinearMap = M_dual :=
    Submodule.map_comap_eq_of_surjective eJ.surjective M_dual
  have hdual_Sea : (symplecticDual S_ea).map eJ.toLinearMap = M := by
    rw [map_symplecticDual_phiLinearEquiv F K hdeg hβK S_ea, hS_ea_map]
    exact additiveAltDual_additiveAltDual hdeg hβK M
  have hrad_Sea : (symplecticRadical S_ea).map eJ.toLinearMap = M₀ := by
    rw [symplecticRadical_def, Submodule.map_inf _ eJ.injective, hdual_Sea, hS_ea_map]
    have hinf : M_dual ⊓ M = additiveAltRadical F K βK M := by
      rw [additiveAltRadical_def, inf_comm]
    rw [hinf, hradM]
  have hl_Sea : Module.finrank F (symplecticRadical S_ea) = l := by
    rw [← LinearEquiv.finrank_map_eq eJ (symplecticRadical S_ea), hrad_Sea, hdimM₀]
  let c := Fintype.card J₁ + Fintype.card J₂ - l - k
  have hdim_Sea : Module.finrank F S_ea = l + 2 * c := by
    rw [← LinearEquiv.finrank_map_eq eJ S_ea, hS_ea_map]
    have hsum := finrank_add_finrank_additiveAltDual hdeg hβK M
    rw [hdimM, Fintype.card_sum] at hsum
    change l + 2 * k + Module.finrank F ↥M_dual = _ at hsum
    omega
  have hcl_le : c + l ≤ Fintype.card (J₁ ⊕ J₂) := by
    rw [Fintype.card_sum]; omega
  let 𝒮_ea : Subgroup (Matrix.quditPauliGroup α β (J₁ ⊕ J₂)) :=
    pauliTauComap hαβ (S_ea.restrictScalars (ZMod p))
  have htau_ea : pauliTau hαβ '' (𝒮_ea : Set (Matrix.quditPauliGroup α β (J₁ ⊕ J₂))) =
      (S_ea : Set (SymplecticSpace F (J₁ ⊕ J₂))) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, 𝒮_ea, mem_pauliTauComap_iff,
      Submodule.restrictScalars_mem]
    exact ⟨fun ⟨y, hx, hEq⟩ ↦ hEq ▸ hx,
      fun hx ↦ ⟨pauliLiftGroupElem (α := α) (β := β) x,
        by rw [pauliTau_pauliLiftGroupElem hαβ x]; exact hx,
        pauliTau_pauliLiftGroupElem hαβ x⟩⟩
  obtain ⟨_, _, _, _, _, hAI_tau, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮_ea S_ea htau_ea
  have hdist_all : ∀ U ∈ pauliCentralizer 𝒮_ea,
      pauliTau hαβ U ∉
        pauliTau hαβ '' ((𝒮_ea ⊓ pauliCentralizer 𝒮_ea :
          Subgroup (Matrix.quditPauliGroup α β (J₁ ⊕ J₂))) :
          Set (Matrix.quditPauliGroup α β (J₁ ⊕ J₂))) →
      Set.hammingMinDist ((C ⊔ C' : Submodule F (J₁ → K)) : Set (J₁ → K)) +
        Set.hammingMinDist (E : Set (J₂ → K)) ≤ pauliWeight hαβ U := by
    intro U hU_cent hU_not
    have hU_dual : pauliTau hαβ U ∈ symplecticDual S_ea := by
      rwa [← pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮_ea S_ea htau_ea]
    have hU_not_rad : pauliTau hαβ U ∉ symplecticRadical S_ea := by
      rwa [← SetLike.mem_coe, ← hAI_tau]
    let w : J₁ ⊕ J₂ → K := eJ (pauliTau hαβ U)
    have hw_M : w ∈ M := by
      have : w ∈ (symplecticDual S_ea).map eJ.toLinearMap := ⟨pauliTau hαβ U, hU_dual, rfl⟩
      rwa [hdual_Sea] at this
    have hw_notM₀ : w ∉ M₀ := by
      intro hw₀
      apply hU_not_rad
      have : w ∈ (symplecticRadical S_ea).map eJ.toLinearMap := by rwa [hrad_Sea]
      obtain ⟨y, hy, hyw⟩ := this
      exact eJ.injective hyw ▸ hy
    obtain ⟨w₀, hw₀, wₑ, hwₑ, hw_eq⟩ := Submodule.mem_sup.mp hw_M
    obtain ⟨a, ha_eq⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hw₀
    obtain ⟨b, hb_eq⟩ := Submodule.mem_span_range_iff_exists_fun F |>.mp hwₑ
    have hb_ne : b ≠ 0 := by
      intro hb0
      apply hw_notM₀
      have hwₑ0 : wₑ = 0 := by rw [← hb_eq]; simp [hb0]
      rwa [← hw_eq, hwₑ0, add_zero]
    let u₁ : J₁ → K := (∑ i : Fin l, a i • G i) + (∑ i : Fin (2 * k), b i • G' i)
    let u₂ : J₂ → K := ∑ i : Fin (2 * k), b i • EMat i
    have hw_elim : w = Sum.elim u₁ u₂ := by
      rw [← hw_eq, ← ha_eq, ← hb_eq]
      ext z; rcases z with j | j <;> simp [rowG, rowGE, u₁, u₂]
    have hu₁_mem : u₁ ∈ C ⊔ C' := by
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · rw [← hG_span]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [← hG'_span]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu₁_ne : u₁ ≠ 0 := by
      intro hu₁0
      have hsumG : ∑ i : Fin l, a i • G i ∈ C := by
        rw [← hG_span]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hsumG' : ∑ i : Fin (2 * k), b i • G' i ∈ C' := by
        rw [← hG'_span]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have heq : ∑ i : Fin (2 * k), b i • G' i = -(∑ i : Fin l, a i • G i) :=
        eq_neg_of_add_eq_zero_right hu₁0
      have hmem_both : ∑ i : Fin (2 * k), b i • G' i ∈ C ⊓ C' :=
        ⟨heq ▸ C.neg_mem hsumG, hsumG'⟩
      rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem_both
      exact hb_ne (funext (Fintype.linearIndependent_iff.mp hG'_li b hmem_both))
    have hu₂_mem : u₂ ∈ E := by
      rw [← hE_span]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu₂_ne : u₂ ≠ 0 := fun hu₂0 ↦
      hb_ne (funext (Fintype.linearIndependent_iff.mp hE_li b hu₂0))
    have hd1 : Set.hammingMinDist ((C ⊔ C' : Submodule F (J₁ → K)) : Set (J₁ → K)) ≤
        hammingNorm u₁ :=
      Set.hammingMinDist_le_hammingNorm (C ⊔ C').zero_mem hu₁_mem hu₁_ne
    have hd2 : Set.hammingMinDist (E : Set (J₂ → K)) ≤ hammingNorm u₂ :=
      Set.hammingMinDist_le_hammingNorm E.zero_mem hu₂_mem hu₂_ne
    have hwt_w : pauliWeight hαβ U = hammingNorm u₁ + hammingNorm u₂ := by
      rw [pauliWeight_def, ← hammingNorm_phiMap F K hdeg hβK (pauliTau hαβ U)]
      change hammingNorm w = _
      rw [hw_elim]
      simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ by by_cases h : u₁ j = 0 <;> simp [h])
        (Finset.sum_congr rfl fun j _ ↦ by by_cases h : u₂ j = 0 <;> simp [h])
    omega
  refine ⟨hlk_le, 𝒮_ea, S_ea, rfl, htau_ea, hl_Sea, hdim_Sea, hcl_le, hdist_all, fun hk1 ↦ ?_⟩
  have hlt : Module.finrank F S_ea + Module.finrank F (symplecticRadical S_ea) <
      2 * Fintype.card (J₁ ⊕ J₂) := by
    rw [hdim_Sea, hl_Sea, Fintype.card_sum]; omega
  exact le_eaStabilizerDistance_of_forall hαβ 𝒮_ea
    (eaLogicalErrorWeights_nonempty_of_radical_lt hαβ 𝒮_ea S_ea htau_ea hlt) hdist_all

/-- **Combining Additive Codes into an EAQECC-Ne** (`arXiv:2605.23119v1`, Section 4.3, Theorem 6):
pairing the combined EA-stabilizer of `theorem_6_combining_additive_codes` with any Abelian
scalar-free Bob stabilizer `𝒮b` on `JB` of `F`-dimension `r` satisfying `c ≤ |JB| - r`
(`c = n + m - l - k`) produces an `EAQECCNe` with `codeDim = k`, `numEbits = c`,
`bobLogicalDim = |JB| - r`, and Alice logical distance at least `d_1 + d_2`. -/
theorem theorem_6_combining_additive_codes_eaqeccNe {K J₁ J₂ JB : Type*} [Field K] [Finite K]
    [DecidableEq K] [Algebra F K] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
    [Fintype JB] [DecidableEq JB]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (hdeg : Module.finrank F K = 2) {βK : K}
    (hβK : βK ^ 2 - (quadConj F K βK) ^ 2 ≠ 0)
    {l k : ℕ}
    (C C' : Submodule F (J₁ → K)) (E : Submodule F (J₂ → K))
    (G : Fin l → (J₁ → K)) (hG_li : LinearIndependent F G)
    (hG_span : Submodule.span F (Set.range G) = C)
    (G' : Fin (2 * k) → (J₁ → K)) (hG'_li : LinearIndependent F G')
    (hG'_span : Submodule.span F (Set.range G') = C')
    (EMat : Fin (2 * k) → (J₂ → K)) (hE_li : LinearIndependent F EMat)
    (hE_span : Submodule.span F (Set.range EMat) = E)
    (hdisj : Disjoint C C')
    (hso : C ⊔ C' ≤ additiveAltDual F K βK C)
    (hacd : IsAltComplementaryDual F K βK
      (Submodule.span F (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i))))
    (𝒮b : Subgroup (Matrix.quditPauliGroup α β JB))
    (Sb : Submodule F (SymplecticSpace F JB))
    (hSb : pauliTau hαβ '' (𝒮b : Set (Matrix.quditPauliGroup α β JB)) =
      (Sb : Set (SymplecticSpace F JB)))
    (hb_comm : ∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V)
    (hb_free : Disjoint 𝒮b (Subgroup.center (Matrix.quditPauliGroup α β JB)))
    (hb_iso : IsSymplecticIsotropic Sb)
    {r : ℕ} (hr : Module.finrank F Sb = r)
    (hmatch : Fintype.card J₁ + Fintype.card J₂ - l - k ≤ Fintype.card JB - r) :
    ∃ Q : EAQECCNe hαβ (J₁ ⊕ J₂) JB,
      Q.bobStabilizer = 𝒮b ∧
      Q.aliceIsotropicDim = l ∧
      Q.numEbits = Fintype.card J₁ + Fintype.card J₂ - l - k ∧
      Q.bobLogicalDim = Fintype.card JB - r ∧
      Q.codeDim = k ∧
      (1 ≤ k →
        Set.hammingMinDist ((C ⊔ C' : Submodule F (J₁ → K)) : Set (J₁ → K)) +
          Set.hammingMinDist (E : Set (J₂ → K)) ≤ eaStabilizerDistance hαβ Q.aliceStabilizer) := by
  obtain ⟨hlk_le, 𝒮_ea, S_ea, _, htau_ea, hl_Sea, hdim_Sea, _, _, hdist_ea⟩ :=
    theorem_6_combining_additive_codes hαβ hdeg hβK C C' E G hG_li hG_span G' hG'_li hG'_span
      EMat hE_li hE_span hdisj hso hacd
  have hdimSb : Module.finrank F Sb + (Fintype.card JB - r) = Fintype.card JB := by
    have hle : r ≤ Fintype.card JB := by
      have hsum := finrank_add_finrank_symplecticDual Sb
      have hle_dual : Module.finrank F Sb ≤ Module.finrank F (symplecticDual Sb) :=
        Submodule.finrank_mono hb_iso
      omega
    omega
  obtain ⟨Q, hQ1, hQ2, _, hQ5, hQ6, hQ7, hQ8⟩ :=
    theorem_3_subspace_eaqeccNe hαβ 𝒮_ea S_ea htau_ea hl_Sea hdim_Sea 𝒮b Sb hSb hb_comm
      hb_free hdimSb hmatch
  have hcode : Q.codeDim = k := by
    rw [hQ8, Fintype.card_sum]
    omega
  exact ⟨Q, hQ2, hQ5, hQ6, hQ7, hcode, fun hk1 ↦ hQ1 ▸ hdist_ea hk1⟩

end Theorem6

end Papers.arxiv_2605_23119
