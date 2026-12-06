module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Zhang, Jian Dang, Zaichen Zhang,
   "Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum
   Communications", arXiv:2608.24642 (v1), https://arxiv.org/abs/2608.24642. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24642.PEPAnalysis

/-!
# Multi-Group CGIM Block BER and Equivalence with Single-Branch BER

Formalization of the full multi-group CGIM block bit error rate reduction (`CGIM.tex` Section IV,
lines 295–296 and Eq. (16)) and its bridge to joint block-wise ML detection via Corollary 1 under
standard Lean axioms:

* Multi-group CGIM group constellations (`cgimGroupStatesOfAlphabet`) and block constellations
  (`cgimBlockStates`), together with the canonical bijection between `G`-group CGIM blocks and
  `2 G` real branch states (`branchTupleToGroupStates`, `groupStatesToBranchTuple`).
* Block-level bit labels (`cgimBlockLabel`) and exact multi-group CGIM block bit error rate
  (`cgimBlockBER`).
* Exact `𝒞𝒩(0, N₀ I)` law invariance for both in-phase (`despreadGroup N C_g`) and quadrature
  (`-i • despreadGroup N C_g`) branch noise slices (`hasLaw_despreadGroup_slice`,
  `hasLaw_negI_despreadGroup_slice`).
* **Main reduction (`cgimBlockBER_eq_branchBER`)**: on the joint fading-and-noise product space
  `P_h × P_n`, the full multi-group CGIM block BER under greedy detection (`cgimBlockGDDetector`)
  equals the single-branch BER `branchBER` of `branchGDDetector`, yielding the fading-averaged
  full-pair union bound `cgimBlockBER_le_fading_unionBound` and almost-sure equality with any
  measurable joint ML detector (`cgimBlockBER_eq_of_isJointMLMinimizer`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_24642

/-! ### Multi-Group CGIM Constellations and Block Labels -/

/-- Finite set of valid CGIM group states `⟨p_I, p_Q, a_I, a_Q⟩` with `a_I, a_Q ∈ 𝒜`. -/
def cgimGroupStatesOfAlphabet (P : ℕ) (𝒜 : Finset ℝ) : Finset (CgimGroupState P) :=
  ((branchStatesOfAlphabet P 𝒜) ×ˢ (branchStatesOfAlphabet P 𝒜)).map
    ⟨fun vw ↦ ⟨vw.1.code, vw.2.code, vw.1.amp, vw.2.amp⟩, fun vw₁ vw₂ h ↦ by
      rcases vw₁ with ⟨⟨p1, a1⟩, ⟨q1, b1⟩⟩
      rcases vw₂ with ⟨⟨p2, a2⟩, ⟨q2, b2⟩⟩
      rcases CgimGroupState.mk.inj h with ⟨rfl, rfl, rfl, rfl⟩
      rfl⟩

/-- Definitional formula for `cgimGroupStatesOfAlphabet`. -/
theorem cgimGroupStatesOfAlphabet_def (P : ℕ) (𝒜 : Finset ℝ) :
    cgimGroupStatesOfAlphabet P 𝒜 =
      ((branchStatesOfAlphabet P 𝒜) ×ˢ (branchStatesOfAlphabet P 𝒜)).map
        ⟨fun vw ↦ ⟨vw.1.code, vw.2.code, vw.1.amp, vw.2.amp⟩, fun vw₁ vw₂ h ↦ by
          rcases vw₁ with ⟨⟨p1, a1⟩, ⟨q1, b1⟩⟩
          rcases vw₂ with ⟨⟨p2, a2⟩, ⟨q2, b2⟩⟩
          rcases CgimGroupState.mk.inj h with ⟨rfl, rfl, rfl, rfl⟩
          rfl⟩ := by rfl

/-- Membership characterization for `cgimGroupStatesOfAlphabet`. -/
@[simp]
theorem mem_cgimGroupStatesOfAlphabet_iff {P : ℕ} {𝒜 : Finset ℝ} (ug : CgimGroupState P) :
    ug ∈ cgimGroupStatesOfAlphabet P 𝒜 ↔ ug ∈ cgimGroupCandidateSet P 𝒜 := by
  simp only [cgimGroupStatesOfAlphabet_def, Finset.mem_map, Finset.mem_product,
    mem_branchStatesOfAlphabet_iff, mem_cgimGroupCandidateSet_iff, Prod.exists]
  constructor
  · rintro ⟨v, w, ⟨hv, hw⟩, h⟩; cases h; exact ⟨hv, hw⟩
  · intro ⟨hI, hQ⟩
    exact ⟨⟨ug.pI, ug.aI⟩, ⟨ug.pQ, ug.aQ⟩, ⟨hI, hQ⟩, by cases ug; rfl⟩

/-- Finite set of all valid `G`-group CGIM block states `u : Fin G → CgimGroupState P` with
amplitudes in `𝒜`. -/
def cgimBlockStates (G P : ℕ) (𝒜 : Finset ℝ) : Finset (Fin G → CgimGroupState P) :=
  Fintype.piFinset fun _ ↦ cgimGroupStatesOfAlphabet P 𝒜

/-- Definitional formula for `cgimBlockStates`. -/
theorem cgimBlockStates_def (G P : ℕ) (𝒜 : Finset ℝ) :
    cgimBlockStates G P 𝒜 = Fintype.piFinset fun _ ↦ cgimGroupStatesOfAlphabet P 𝒜 := by rfl

/-- Membership characterization for `cgimBlockStates`. -/
@[simp]
theorem mem_cgimBlockStates_iff {G P : ℕ} {𝒜 : Finset ℝ} (u : Fin G → CgimGroupState P) :
    u ∈ cgimBlockStates G P 𝒜 ↔ ∀ g : Fin G, u g ∈ cgimGroupCandidateSet P 𝒜 := by
  simp [cgimBlockStates_def]

/-- Map a `2 G`-tuple of real branch states `(g, 0) ↦ I`, `(g, 1) ↦ Q` to a `G`-group CGIM
block state. -/
def branchTupleToGroupStates {G P : ℕ} (b : Fin G × Fin 2 → BranchState P) :
    Fin G → CgimGroupState P :=
  fun g ↦ ⟨(b (g, 0)).code, (b (g, 1)).code, (b (g, 0)).amp, (b (g, 1)).amp⟩

/-- Map a `G`-group CGIM block state to its `2 G` real branch states `(g, 0) ↦ I`, `(g, 1) ↦ Q`. -/
def groupStatesToBranchTuple {G P : ℕ} (u : Fin G → CgimGroupState P) :
    Fin G × Fin 2 → BranchState P :=
  fun gc ↦ if gc.2 = 0 then ⟨(u gc.1).pI, (u gc.1).aI⟩ else ⟨(u gc.1).pQ, (u gc.1).aQ⟩

/-- Left inverse of `groupStatesToBranchTuple`. -/
@[simp]
theorem branchTupleToGroupStates_groupStatesToBranchTuple {G P : ℕ}
    (u : Fin G → CgimGroupState P) :
    branchTupleToGroupStates (groupStatesToBranchTuple u) = u := by
  ext g <;> simp [branchTupleToGroupStates, groupStatesToBranchTuple]

/-- Right inverse of `groupStatesToBranchTuple`. -/
@[simp]
theorem groupStatesToBranchTuple_branchTupleToGroupStates {G P : ℕ}
    (b : Fin G × Fin 2 → BranchState P) :
    groupStatesToBranchTuple (branchTupleToGroupStates b) = b := by
  ext ⟨g, c⟩
  · have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl <;> simp [branchTupleToGroupStates, groupStatesToBranchTuple]
  · have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl <;> simp [branchTupleToGroupStates, groupStatesToBranchTuple]

private theorem mem_cgimBlockStates_iff_branches {G P : ℕ} {𝒜 : Finset ℝ}
    (u : Fin G → CgimGroupState P) :
    u ∈ cgimBlockStates G P 𝒜 ↔
      ∀ gc : Fin G × Fin 2, groupStatesToBranchTuple u gc ∈ branchStatesOfAlphabet P 𝒜 := by
  rw [mem_cgimBlockStates_iff]
  constructor
  · intro hu ⟨g, c⟩
    have hug : (u g).aI ∈ 𝒜 ∧ (u g).aQ ∈ 𝒜 := (mem_cgimGroupCandidateSet_iff _).mp (hu g)
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl
    · simpa [groupStatesToBranchTuple, mem_branchStatesOfAlphabet_iff] using hug.1
    · simpa [groupStatesToBranchTuple, mem_branchStatesOfAlphabet_iff] using hug.2
  · intro hb g
    have h0 := hb (g, 0)
    have h1 := hb (g, 1)
    simp only [groupStatesToBranchTuple, ↓reduceIte, mem_branchStatesOfAlphabet_iff] at h0
    simp only [groupStatesToBranchTuple, Fin.one_eq_zero_iff, mem_branchStatesOfAlphabet_iff] at h1
    rw [mem_cgimGroupCandidateSet_iff]
    exact ⟨h0, h1⟩

private theorem sum_piFinset_eval_const {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (i₀ : ι) (f : α → ℝ) :
    ∑ t ∈ Fintype.piFinset (fun _ : ι ↦ s), f (t i₀) =
      (s.card ^ (Fintype.card ι - 1) : ℕ) * ∑ v ∈ s, f v := by
  classical
  let rest : Finset ({j : ι // j ≠ i₀} → α) := Fintype.piFinset (fun _ ↦ s)
  have hbij : ∑ t ∈ Fintype.piFinset (fun _ : ι ↦ s), f (t i₀) =
      ∑ p ∈ s ×ˢ rest, f p.1 := by
    refine Finset.sum_bij (fun t _ ↦ (t i₀, fun j ↦ t j.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      exact Finset.mem_product.mpr ⟨ht i₀, Fintype.mem_piFinset.mpr fun j ↦ ht j.1⟩
    · intro t₁ _ t₂ _ heq
      ext j
      by_cases hj : j = i₀
      · subst hj; exact congrArg Prod.fst heq
      · exact congrFun (congrArg Prod.snd heq) ⟨j, hj⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Fintype.mem_piFinset] at hp2
      refine ⟨fun j ↦ if hj : j = i₀ then p.1 else p.2 ⟨j, hj⟩,
        Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
      · split_ifs
        · exact hp1
        · exact hp2 _
      · exact Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])
  rw [hbij, Finset.sum_product]
  dsimp only
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, mul_comm, rest,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_unique]

private theorem sum_cgimBlockStates_branch {G P : ℕ} (𝒜 : Finset ℝ)
    (gc₀ : Fin G × Fin 2) (f : BranchState P → ℝ) :
    ∑ u ∈ cgimBlockStates G P 𝒜, f (groupStatesToBranchTuple u gc₀) =
      ((branchStatesOfAlphabet P 𝒜).card ^ (2 * G - 1) : ℕ) *
        ∑ v ∈ branchStatesOfAlphabet P 𝒜, f v := by
  let all := Fintype.piFinset (fun _ : Fin G × Fin 2 ↦ branchStatesOfAlphabet P 𝒜)
  have hbij : ∑ u ∈ cgimBlockStates G P 𝒜, f (groupStatesToBranchTuple u gc₀) =
      ∑ t ∈ all, f (t gc₀) := by
    refine Finset.sum_bij (fun u _ ↦ groupStatesToBranchTuple u) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u hu
      exact Fintype.mem_piFinset.mpr ((mem_cgimBlockStates_iff_branches u).mp hu)
    · intro u₁ _ u₂ _ heq
      simpa using congrArg branchTupleToGroupStates heq
    · intro t ht
      refine ⟨branchTupleToGroupStates t, (mem_cgimBlockStates_iff_branches _).mpr ?_,
        groupStatesToBranchTuple_branchTupleToGroupStates t⟩
      intro gc
      rw [groupStatesToBranchTuple_branchTupleToGroupStates]
      exact Fintype.mem_piFinset.mp ht gc
  rw [hbij, sum_piFinset_eval_const]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Cardinality of `cgimBlockStates G P 𝒜` equals `(branchStatesOfAlphabet P 𝒜).card ^ (2 * G)`. -/
theorem card_cgimBlockStates (G P : ℕ) (𝒜 : Finset ℝ) :
    (cgimBlockStates G P 𝒜).card = (branchStatesOfAlphabet P 𝒜).card ^ (2 * G) := by
  by_cases hG : G = 0
  · subst hG
    simp [cgimBlockStates_def]
  · have hpos : 0 < G := Nat.pos_of_ne_zero hG
    have h2 := sum_cgimBlockStates_branch (G := G) (P := P) 𝒜 (⟨0, hpos⟩, 0) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_mul] at h2
    have hnat : (cgimBlockStates G P 𝒜).card =
        (branchStatesOfAlphabet P 𝒜).card ^ (2 * G - 1) * (branchStatesOfAlphabet P 𝒜).card := by
      exact_mod_cast h2
    rw [hnat, ← pow_succ, show 2 * G - 1 + 1 = 2 * G by omega]

/-- Block bit-label vector of length `2 G b_br` induced by a branch bit labeling `label`. -/
def cgimBlockLabel {G P bbr : ℕ} (label : BranchState P → (Fin bbr → Bool))
    (u : Fin G → CgimGroupState P) : (Fin G × Fin 2 × Fin bbr) → Bool :=
  fun gcj ↦ label (groupStatesToBranchTuple u (gcj.1, gcj.2.1)) gcj.2.2

/-- Definitional formula for `cgimBlockLabel`. -/
theorem cgimBlockLabel_def {G P bbr : ℕ} (label : BranchState P → (Fin bbr → Bool))
    (u : Fin G → CgimGroupState P) :
    cgimBlockLabel label u =
      fun gcj ↦ label (groupStatesToBranchTuple u (gcj.1, gcj.2.1)) gcj.2.2 := by rfl

/-- Total Hamming bit errors across a CGIM block decompose as the sum of the `2 G` single-branch
Hamming bit errors. -/
theorem hammingDist_cgimBlockLabel {G P bbr : ℕ} (label : BranchState P → (Fin bbr → Bool))
    (u u' : Fin G → CgimGroupState P) :
    hammingDist (cgimBlockLabel label u) (cgimBlockLabel label u') =
      ∑ gc : Fin G × Fin 2,
        hammingDist (label (groupStatesToBranchTuple u gc))
          (label (groupStatesToBranchTuple u' gc)) := by
  simp only [hammingDist, Finset.card_filter, Fintype.sum_prod_type, cgimBlockLabel_def label]

/-- Exact average bit error rate of a multi-group CGIM block detector `det` over equiprobable
blocks `u ∈ blockStates` with `2 G b_br` bits per block. -/
def cgimBlockBER {Ω : Type*} [MeasurableSpace Ω] {G P bbr : ℕ}
    (blockStates : Finset (Fin G → CgimGroupState P))
    (label : BranchState P → (Fin bbr → Bool))
    (P_tx : (Fin G → CgimGroupState P) → Measure Ω)
    (det : Ω → (Fin G → CgimGroupState P)) : ℝ :=
  ((blockStates.card * (2 * G * bbr) : ℕ) : ℝ)⁻¹ *
    ∑ u ∈ blockStates,
      ∫ ω, (hammingDist (cgimBlockLabel label u) (cgimBlockLabel label (det ω)) : ℝ) ∂(P_tx u)

/-- Definitional formula for `cgimBlockBER`. -/
theorem cgimBlockBER_def {Ω : Type*} [MeasurableSpace Ω] {G P bbr : ℕ}
    (blockStates : Finset (Fin G → CgimGroupState P))
    (label : BranchState P → (Fin bbr → Bool))
    (P_tx : (Fin G → CgimGroupState P) → Measure Ω)
    (det : Ω → (Fin G → CgimGroupState P)) :
    cgimBlockBER blockStates label P_tx det =
      ((blockStates.card * (2 * G * bbr) : ℕ) : ℝ)⁻¹ *
        ∑ u ∈ blockStates,
          ∫ ω, (hammingDist (cgimBlockLabel label u) (cgimBlockLabel label (det ω)) : ℝ)
            ∂(P_tx u) := by rfl

/-! ### Per-Branch Despread Noise Laws and Matched-Filter Reductions -/

private def despreadGroupLinearOp {G Nr P L : ℕ}
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) :
    Matrix (Fin Nr × Fin P) (Fin Nr × Fin L) ℂ :=
  Matrix.of fun rp rl ↦ if rp.1 = rl.1 then (C g rp.2 rl.2 : ℂ) else 0

private theorem despreadGroupLinearOp_mulVec {G Nr P L : ℕ}
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) (z : (Fin Nr × Fin L) → ℂ)
    (r : Fin Nr) (p : Fin P) :
    (despreadGroupLinearOp C g *ᵥ z) (r, p) =
      despreadGroup (Matrix.of fun r' l' ↦ z (r', l')) (C g) r p := by
  simp only [Matrix.mulVec, dotProduct, despreadGroupLinearOp, Matrix.of_apply, despreadGroup_apply,
    ite_mul, zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_comm]
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Ne.symm hr']
  · simp

private theorem despreadGroupLinearOp_mul_conjTranspose {G Nr P L : ℕ}
    {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C) (g : Fin G) :
    despreadGroupLinearOp C g * (despreadGroupLinearOp C g)ᴴ =
      (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ) := by
  ext rp₁ rp₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, despreadGroupLinearOp, Matrix.of_apply,
    apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.ext_iff]
  by_cases hr : rp₁.1 = rp₂.1
  · rw [Finset.sum_eq_single rp₁.1]
    · have hdotc : (∑ l : Fin L, (C g rp₁.2 l : ℂ) * (C g rp₂.2 l : ℂ)) =
          if rp₁.2 = rp₂.2 then 1 else 0 := by
        rw [show (∑ l : Fin L, (C g rp₁.2 l : ℂ) * (C g rp₂.2 l : ℂ)) =
            Complex.ofReal (C g rp₁.2 ⬝ᵥ C g rp₂.2) by simp [dotProduct],
          hC.dotProduct_eq g g rp₁.2 rp₂.2]
        split_ifs <;> simp_all
      simpa [hr] using hdotc
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hr']
    · simp
  · simp only [hr, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : rp₁.1 = r' <;> by_cases h2 : rp₂.1 = r'
    · exact absurd (h1.trans h2.symm) hr
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1]

/-- For each group `g`, the despread noise matrix `despreadGroup N (C g)` has law
`𝒞𝒩(0, N₀ I_{N_r × P})`. -/
theorem hasLaw_despreadGroup_slice {Ωn : Type*} [MeasurableSpace Ωn] {Pn : Measure Ωn}
    {G Nr P L : ℕ} {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (g : Fin G) {N0 : ℝ} (hN0 : 0 ≤ N0) {N : Ωn → (Fin Nr × Fin L) → ℂ}
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) Pn) :
    HasLaw
      (fun ωn (rp : Fin Nr × Fin P) ↦
        despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g) rp.1 rp.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) Pn := by
  have hCov :
      ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)).PosSemidef := by
    rw [show ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)) =
        N0 • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ) by
      ext i j; simp [Complex.real_smul]]
    exact Matrix.PosSemidef.one.smul hN0
  have haff := hN.affine_properComplexGaussianMeasure hCov (despreadGroupLinearOp C g) 0
  have hcov_out :
      despreadGroupLinearOp C g *
          ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)) *
          (despreadGroupLinearOp C g)ᴴ =
        (N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      despreadGroupLinearOp_mul_conjTranspose hC g]
  rw [Matrix.mulVec_zero, add_zero, hcov_out] at haff
  have hfun : (fun ωn ↦ despreadGroupLinearOp C g *ᵥ N ωn + 0) =
      fun ωn (rp : Fin Nr × Fin P) ↦
        despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g) rp.1 rp.2 := by
    ext ωn ⟨r, p⟩; simp [despreadGroupLinearOp_mulVec]
  rwa [hfun] at haff

/-- Multiplying the despread noise of group `g` by `-i` (mapping quadrature branch statistics to
real-part form) preserves the exact `𝒞𝒩(0, N₀ I_{N_r × P})` law. -/
theorem hasLaw_negI_despreadGroup_slice {Ωn : Type*} [MeasurableSpace Ωn] {Pn : Measure Ωn}
    {G Nr P L : ℕ} {C : Fin G → Matrix (Fin P) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    (g : Fin G) {N0 : ℝ} (hN0 : 0 ≤ N0) {N : Ωn → (Fin Nr × Fin L) → ℂ}
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) Pn) :
    HasLaw
      (fun ωn (rp : Fin Nr × Fin P) ↦
        (-Complex.I) * despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g) rp.1 rp.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) Pn := by
  have hCov :
      ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)).PosSemidef := by
    rw [show ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)) =
        N0 • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ) by
      ext i j; simp [Complex.real_smul]]
    exact Matrix.PosSemidef.one.smul hN0
  let L1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin L) ℂ :=
    ((-Complex.I) • despreadGroupLinearOp C g)
  have haff := hN.affine_properComplexGaussianMeasure hCov L1 0
  have hL1 : L1 * L1ᴴ = 1 := by
    dsimp only [L1]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      despreadGroupLinearOp_mul_conjTranspose hC g]
    simp
  have hcov_out :
      L1 * ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ)) * L1ᴴ =
        (N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hL1]
  rw [Matrix.mulVec_zero, add_zero, hcov_out] at haff
  have hfun : (fun ωn ↦ L1 *ᵥ N ωn + 0) =
      fun ωn (rp : Fin Nr × Fin P) ↦
        (-Complex.I) * despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g) rp.1 rp.2 := by
    ext ωn ⟨r, p⟩
    dsimp only [L1]
    rw [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      despreadGroupLinearOp_mulVec]
  rwa [hfun] at haff

private theorem matchedFilterOutput_re_negI {Nr P : ℕ} (h : Fin Nr → ℂ)
    (R : Matrix (Fin Nr) (Fin P) ℂ) (p : Fin P) :
    (matchedFilterOutput h ((-Complex.I) • R) p).re = (matchedFilterOutput h R p).im := by
  have hm : matchedFilterOutput h ((-Complex.I) • R) p =
      (-Complex.I) * matchedFilterOutput h R p := by
    simp only [matchedFilterOutput_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hm]
  simp

private theorem matchedFilterOutput_re_despread_I {G Nr P : ℕ} (h : Fin Nr → ℂ)
    (ug : CgimGroupState P) (Ng : Matrix (Fin Nr) (Fin P) ℂ) (p : Fin P) :
    (matchedFilterOutput h
        (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng) p).re =
      (matchedFilterOutput h
        (noiselessBranchResponse G h ⟨ug.pI, ug.aI⟩ + Ng) p).re := by
  have hdiff : matchedFilterOutput h
        (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng) p -
      matchedFilterOutput h (noiselessBranchResponse G h ⟨ug.pI, ug.aI⟩ + Ng) p =
      Complex.I * (((mrcChannelGain h / Real.sqrt G * ug.aQ *
        (if p = ug.pQ then 1 else 0) : ℝ) : ℂ)) := by
    rw [mrcChannelGain_def]
    have hsplit : ∀ r : Fin Nr,
        star (h r) * (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ r p + Ng r p) -
          star (h r) * (noiselessBranchResponse G h ⟨ug.pI, ug.aI⟩ r p + Ng r p) =
        Complex.I * ((Complex.ofReal (‖h r‖ ^ 2) / (Real.sqrt G : ℂ)) *
          (ug.aQ : ℂ) * (if p = ug.pQ then 1 else 0)) := by
      intro r
      have hhc : star (h r) * h r = ((‖h r‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.conj_mul']
      calc
        star (h r) * (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ r p + Ng r p) -
            star (h r) * (noiselessBranchResponse G h ⟨ug.pI, ug.aI⟩ r p + Ng r p)
          = Complex.I * (((star (h r) * h r) / (Real.sqrt G : ℂ)) *
              (ug.aQ : ℂ) * (if p = ug.pQ then 1 else 0)) := by
            simp only [noiselessDespreadResponse_apply, noiselessBranchResponse_apply,
              stdBasisVec_apply, normBranchAmp_apply]
            push_cast
            ring
        _ = _ := by rw [hhc]
    simp only [matchedFilterOutput_apply, Matrix.add_apply]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ ↦ hsplit r]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
    by_cases hpQ : p = ug.pQ <;> simp [hpQ]
  have hre : (matchedFilterOutput h
        (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng) p -
      matchedFilterOutput h (noiselessBranchResponse G h ⟨ug.pI, ug.aI⟩ + Ng) p).re = 0 := by
    rw [hdiff]; simp
  linarith [Complex.sub_re
    (matchedFilterOutput h (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng) p)
    (matchedFilterOutput h (noiselessBranchResponse G h ⟨ug.pI, ug.aI⟩ + Ng) p)]

private theorem matchedFilterOutput_im_despread_Q {G Nr P : ℕ} (h : Fin Nr → ℂ)
    (ug : CgimGroupState P) (Ng : Matrix (Fin Nr) (Fin P) ℂ) (p : Fin P) :
    (matchedFilterOutput h
        (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng) p).im =
      (matchedFilterOutput h
        (noiselessBranchResponse G h ⟨ug.pQ, ug.aQ⟩ + (-Complex.I) • Ng) p).re := by
  rw [← matchedFilterOutput_re_negI]
  have hdiff : matchedFilterOutput h
        ((-Complex.I) • (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng)) p -
      matchedFilterOutput h
        (noiselessBranchResponse G h ⟨ug.pQ, ug.aQ⟩ + (-Complex.I) • Ng) p =
      Complex.I * (((-(mrcChannelGain h) / Real.sqrt G * ug.aI *
        (if p = ug.pI then 1 else 0) : ℝ) : ℂ)) := by
    rw [mrcChannelGain_def]
    have hsplit : ∀ r : Fin Nr,
        star (h r) * ((-Complex.I) *
            (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ r p + Ng r p)) -
          star (h r) * (noiselessBranchResponse G h ⟨ug.pQ, ug.aQ⟩ r p + (-Complex.I) * Ng r p) =
        Complex.I * ((-(Complex.ofReal (‖h r‖ ^ 2)) / (Real.sqrt G : ℂ)) *
          (ug.aI : ℂ) * (if p = ug.pI then 1 else 0)) := by
      intro r
      have hhc : star (h r) * h r = ((‖h r‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.conj_mul']
      calc
        star (h r) * ((-Complex.I) *
              (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ r p + Ng r p)) -
            star (h r) * (noiselessBranchResponse G h ⟨ug.pQ, ug.aQ⟩ r p + (-Complex.I) * Ng r p)
          = Complex.I * ((-(star (h r) * h r) / (Real.sqrt G : ℂ)) *
              (ug.aI : ℂ) * (if p = ug.pI then 1 else 0)) -
            (Complex.I ^ 2 + 1) * (((star (h r) * h r) / (Real.sqrt G : ℂ)) *
              (ug.aQ : ℂ) * (if p = ug.pQ then 1 else 0)) := by
            simp only [noiselessDespreadResponse_apply, noiselessBranchResponse_apply,
              stdBasisVec_apply, normBranchAmp_apply]
            push_cast
            ring
        _ = _ := by rw [Complex.I_sq, hhc]; ring
    simp only [matchedFilterOutput_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ ↦ hsplit r]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_neg_distrib]
    by_cases hpI : p = ug.pI <;> simp [hpI]
  have hre : (matchedFilterOutput h
        ((-Complex.I) • (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng)) p -
      matchedFilterOutput h
        (noiselessBranchResponse G h ⟨ug.pQ, ug.aQ⟩ + (-Complex.I) • Ng) p).re = 0 := by
    rw [hdiff]; simp
  linarith [Complex.sub_re
    (matchedFilterOutput h
      ((-Complex.I) • (noiselessDespreadResponse G h ug.pI ug.pQ ug.aI ug.aQ + Ng)) p)
    (matchedFilterOutput h (noiselessBranchResponse G h ⟨ug.pQ, ug.aQ⟩ + (-Complex.I) • Ng) p)]

/-! ### Block Observation, Greedy Block Detector, and Reduction to Branch BER -/

/-- Received channel-and-block observation `(h, Y)` for transmitted `G`-group CGIM block `u`. -/
def cgimBlockObservation {Ωh Ωn : Type*} (G Nr P L : ℕ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (h : Ωh → Fin Nr → ℂ)
    (N : Ωn → (Fin Nr × Fin L) → ℂ) (u : Fin G → CgimGroupState P) (ω : Ωh × Ωn) :
    (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) :=
  (h ω.1, fun r l ↦
    cgimReceivedBlock (h ω.1) (cgimTransmitSignal C u) (Matrix.of fun r' l' ↦ N ω.2 (r', l')) r l)

/-- Definitional formula for `cgimBlockObservation`. -/
theorem cgimBlockObservation_def {Ωh Ωn : Type*} (G Nr P L : ℕ)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (h : Ωh → Fin Nr → ℂ)
    (N : Ωn → (Fin Nr × Fin L) → ℂ) (u : Fin G → CgimGroupState P) (ω : Ωh × Ωn) :
    cgimBlockObservation G Nr P L C h N u ω =
      (h ω.1, fun r l ↦
        cgimReceivedBlock (h ω.1) (cgimTransmitSignal C u)
          (Matrix.of fun r' l' ↦ N ω.2 (r', l')) r l) := by rfl

private theorem measurable_cgimBlockObservation {Ωh Ωn : Type*} [MeasurableSpace Ωh]
    [MeasurableSpace Ωn] (G Nr P L : ℕ) (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h)
    {N : Ωn → (Fin Nr × Fin L) → ℂ} (hm_N : Measurable N) (u : Fin G → CgimGroupState P) :
    Measurable (cgimBlockObservation G Nr P L C h N u) := by
  rw [show cgimBlockObservation G Nr P L C h N u = fun ω ↦
      (h ω.1, fun r l ↦ h ω.1 r * cgimTransmitSignal C u l + N ω.2 (r, l)) by
    ext ω <;> simp [cgimBlockObservation_def]]
  refine Measurable.prodMk (hm_h.comp measurable_fst)
    (Measurable.of_eval fun r ↦ Measurable.of_eval fun l ↦ ?_)
  have h1 : Measurable (fun ω : Ωh × Ωn ↦ h ω.1 r) :=
    (measurable_pi_apply r).comp (hm_h.comp measurable_fst)
  have h2 : Measurable (fun ω : Ωh × Ωn ↦ N ω.2 (r, l)) :=
    (measurable_pi_apply (r, l)).comp (hm_N.comp measurable_snd)
  exact (h1.mul_const _).add h2

/-- Concrete multi-group CGIM greedy detector mapping `(h, Y)` via group-wise despreading
`R_g = Y C_gᵀ`, matched filtering `hᴴ R_g`, and separable I/Q branch greedy decisions. -/
def cgimBlockGDDetector (G L : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {Nr P : ℕ} [NeZero P]
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ)) : Fin G → CgimGroupState P :=
  fun g ↦ gdGroupDecision (mrcChannelGain obs.1) G 𝒜 h𝒜
    (matchedFilterOutput obs.1 (despreadGroup (Matrix.of obs.2) (C g)))

/-- Definitional formula for `cgimBlockGDDetector`. -/
theorem cgimBlockGDDetector_def (G L : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {Nr P : ℕ} [NeZero P]
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ)) :
    cgimBlockGDDetector G L 𝒜 h𝒜 C obs =
      fun g ↦ gdGroupDecision (mrcChannelGain obs.1) G 𝒜 h𝒜
        (matchedFilterOutput obs.1 (despreadGroup (Matrix.of obs.2) (C g))) := by rfl

/-- `cgimBlockGDDetector` always produces a valid CGIM block state in `cgimBlockStates G P 𝒜`. -/
theorem cgimBlockGDDetector_mem (G L : ℕ) (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) {Nr P : ℕ} [NeZero P]
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ)) :
    cgimBlockGDDetector G L 𝒜 h𝒜 C obs ∈ cgimBlockStates G P 𝒜 := by
  rw [mem_cgimBlockStates_iff]
  intro g
  have hgd := isGDGroupDecision_gdGroupDecision (mrcChannelGain obs.1) G 𝒜 h𝒜
    (matchedFilterOutput obs.1 (despreadGroup (Matrix.of obs.2) (C g)))
  rw [isGDGroupDecision_def, isGDBranchDecision_def, isGDBranchDecision_def,
    isNearestPamSlicer_def, isNearestPamSlicer_def] at hgd
  rw [mem_cgimGroupCandidateSet_iff]
  exact ⟨hgd.1.2.1, hgd.2.2.1⟩

private theorem branchGDDetector_eq_of_mf_re_eq {G Nr P : ℕ} [NeZero P]
    (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty) (h : Fin Nr → ℂ)
    (R₁ R₂ : Matrix (Fin Nr) (Fin P) ℂ)
    (heq : ∀ p : Fin P, (matchedFilterOutput h R₁ p).re = (matchedFilterOutput h R₂ p).re) :
    branchGDDetector G 𝒜 h𝒜 h R₁ = branchGDDetector G 𝒜 h𝒜 h R₂ := by
  have hcongr : ∀ y₁ y₂ : Fin P → ℝ, y₁ = y₂ →
      (let d := gdBranchDecision (mrcChannelGain h) G 𝒜 h𝒜 y₁
       (⟨d.1, d.2⟩ : BranchState P)) =
      (let d := gdBranchDecision (mrcChannelGain h) G 𝒜 h𝒜 y₂
       ⟨d.1, d.2⟩) := fun y₁ y₂ hy ↦ hy ▸ rfl
  rw [branchGDDetector_def, branchGDDetector_def]
  exact hcongr _ _ (funext heq)

private theorem groupStatesToBranchTuple_cgimBlockGDDetector
    {G Nr P L : ℕ} [NeZero P] (𝒜 : Finset ℝ) (h𝒜 : 𝒜.Nonempty)
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ)) (gc : Fin G × Fin 2) :
    groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) gc =
      if gc.2 = 0 then
        branchGDDetector G 𝒜 h𝒜 obs.1 (despreadGroup (Matrix.of obs.2) (C gc.1))
      else
        branchGDDetector G 𝒜 h𝒜 obs.1
          ((-Complex.I) • despreadGroup (Matrix.of obs.2) (C gc.1)) := by
  simp only [groupStatesToBranchTuple, cgimBlockGDDetector_def, gdGroupDecision_def,
    branchGDDetector_def]
  split_ifs
  · rfl
  · have hcongr : ∀ y₁ y₂ : Fin P → ℝ, y₁ = y₂ →
        (⟨(gdBranchDecision (mrcChannelGain obs.1) G 𝒜 h𝒜 y₁).1,
          (gdBranchDecision (mrcChannelGain obs.1) G 𝒜 h𝒜 y₁).2⟩ : BranchState P) =
        ⟨(gdBranchDecision (mrcChannelGain obs.1) G 𝒜 h𝒜 y₂).1,
          (gdBranchDecision (mrcChannelGain obs.1) G 𝒜 h𝒜 y₂).2⟩ :=
      fun _ _ hy ↦ hy ▸ rfl
    exact hcongr _ _ (funext fun p ↦ (matchedFilterOutput_re_negI obs.1 _ p).symm)

private theorem measurable_despreadObsMap {G Nr P L : ℕ}
    (C : Fin G → Matrix (Fin P) (Fin L) ℝ) (g : Fin G) (scale : ℂ) :
    Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      (obs.1, fun r p ↦ scale * despreadGroup (Matrix.of obs.2) (C g) r p)) := by
  refine Measurable.prodMk measurable_fst
    (Measurable.of_eval fun r ↦ Measurable.of_eval fun p ↦ ?_)
  rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      scale * despreadGroup (Matrix.of obs.2) (C g) r p) =
      fun obs ↦ scale * ∑ l : Fin L, obs.2 r l * (C g p l : ℂ) by
    ext obs; simp [despreadGroup_apply]]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
    ((measurable_pi_apply l).comp ((measurable_pi_apply r).comp measurable_snd)).mul_const _)

private theorem measurable_comp_cgimBlockGDDetector_branch {G Nr P L : ℕ} [NeZero P]
    {𝒜 : Finset ℝ} (h𝒜 : 𝒜.Nonempty) (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (gc : Fin G × Fin 2) {β : Type*} [MeasurableSpace β] (f : BranchState P → β) :
    Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      f (groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) gc)) := by
  rcases gc with ⟨g, c⟩
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hc01 with rfl | rfl
  · have heq : (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
        f (groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) (g, 0))) =
        fun obs ↦ f (branchGDDetector G 𝒜 h𝒜 obs.1
          (Matrix.of fun r p ↦ 1 * despreadGroup (Matrix.of obs.2) (C g) r p)) := by
      ext obs
      rw [groupStatesToBranchTuple_cgimBlockGDDetector]
      simp only [↓reduceIte]
      congr 2; ext r p; simp
    rw [heq]
    exact (measurable_comp_branchGDDetector h𝒜 f).comp (measurable_despreadObsMap C g 1)
  · have heq : (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
        f (groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) (g, 1))) =
        fun obs ↦ f (branchGDDetector G 𝒜 h𝒜 obs.1
          (Matrix.of fun r p ↦ (-Complex.I) * despreadGroup (Matrix.of obs.2) (C g) r p)) := by
      ext obs
      rw [groupStatesToBranchTuple_cgimBlockGDDetector,
        ite_eq_right_iff.mpr fun h0 ↦ by dsimp at h0; omega]
      congr 2
    rw [heq]
    exact (measurable_comp_branchGDDetector h𝒜 f).comp (measurable_despreadObsMap C g (-Complex.I))

private theorem measurableSet_cgimBlockGDDetector_preimage {G Nr P L : ℕ} [NeZero P]
    {𝒜 : Finset ℝ} (h𝒜 : 𝒜.Nonempty) (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (w : Fin G → CgimGroupState P) :
    MeasurableSet (cgimBlockGDDetector (Nr := Nr) G L 𝒜 h𝒜 C ⁻¹' {w}) := by
  have heq : cgimBlockGDDetector (Nr := Nr) G L 𝒜 h𝒜 C ⁻¹' {w} =
      ⋂ gc : Fin G × Fin 2,
        (fun obs ↦ decide (groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) gc =
          groupStatesToBranchTuple w gc)) ⁻¹' {true} := by
    ext obs
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, decide_eq_true_eq]
    constructor
    · intro h gc; rw [h]
    · intro h
      have hbt : groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) =
          groupStatesToBranchTuple w := funext h
      simpa using congrArg branchTupleToGroupStates hbt
  rw [heq]
  exact MeasurableSet.iInter fun gc ↦
    (measurable_comp_cgimBlockGDDetector_branch (Nr := Nr) h𝒜 C gc
      (fun x ↦ decide (x = groupStatesToBranchTuple w gc))) (measurableSet_singleton true)

private theorem measurable_cgimBlockBitErrors {G Nr P L bbr : ℕ} [NeZero P]
    {𝒜 : Finset ℝ} (h𝒜 : 𝒜.Nonempty) (C : Fin G → Matrix (Fin P) (Fin L) ℝ)
    (label : BranchState P → (Fin bbr → Bool)) (u : Fin G → CgimGroupState P) :
    Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      (hammingDist (cgimBlockLabel label u)
        (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 h𝒜 C obs)) : ℝ)) := by
  rw [show (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      (hammingDist (cgimBlockLabel label u)
        (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 h𝒜 C obs)) : ℝ)) =
      fun obs ↦ ∑ gc : Fin G × Fin 2,
        (hammingDist (label (groupStatesToBranchTuple u gc))
          (label (groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) gc)) : ℝ) by
    ext obs; rw [hammingDist_cgimBlockLabel]; push_cast; rfl]
  exact Finset.measurable_sum _ fun gc _ ↦
    measurable_comp_cgimBlockGDDetector_branch (Nr := Nr) h𝒜 C gc
      (fun w ↦ (hammingDist (label (groupStatesToBranchTuple u gc)) (label w) : ℝ))

private theorem prod_branch_integral_eq_gaussian {Ωh Ωn : Type*}
    [MeasurableSpace Ωh] [MeasurableSpace Ωn] {Ph : Measure Ωh} {Pn : Measure Ωn}
    [IsProbabilityMeasure Ph] [IsProbabilityMeasure Pn]
    {G Nr P : ℕ} {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h)
    {N0 : ℝ} {Nb : Ωn → (Fin Nr × Fin P) → ℂ} (hm_Nb : Measurable Nb)
    (hNb : HasLaw Nb
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) Pn)
    (v : BranchState P) (F : ((Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ)) → ℝ)
    (hm_F : Measurable F) {B : ℝ} (hbdd : ∀ obs, ‖F obs‖ ≤ B) :
    ∫ ω : Ωh × Ωn,
        F (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p))
        ∂(Ph.prod Pn) =
      ∫ ωh, ∫ nb : (Fin Nr × Fin P) → ℂ,
        F (h ωh, fun r p ↦ noiselessBranchResponse G (h ωh) v r p + nb (r, p))
        ∂(TauCeti.Probability.properComplexGaussianMeasure 0
          ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) ∂Ph := by
  let G_fn : (Fin Nr → ℂ) × ((Fin Nr × Fin P) → ℂ) → ℝ :=
    fun q ↦ F (q.1, fun r p ↦ noiselessBranchResponse G q.1 v r p + q.2 (r, p))
  have hm_G : Measurable G_fn := by
    refine hm_F.comp (Measurable.prodMk measurable_fst
      (Measurable.of_eval fun r ↦ Measurable.of_eval fun p ↦ ?_))
    rw [show (fun q : (Fin Nr → ℂ) × ((Fin Nr × Fin P) → ℂ) ↦
        noiselessBranchResponse G q.1 v r p + q.2 (r, p)) =
        fun q ↦ q.1 r * (((normBranchAmp G v : ℝ) : ℂ) * if p = v.code then 1 else 0) +
          q.2 (r, p) by ext q; simp [noiselessBranchResponse_apply]]
    exact (((measurable_pi_apply r).comp measurable_fst).mul_const _).add
      ((measurable_pi_apply (r, p)).comp measurable_snd)
  have hint : Integrable (fun ω : Ωh × Ωn ↦ G_fn (h ω.1, Nb ω.2)) (Ph.prod Pn) :=
    Integrable.of_bound ((hm_G.comp (hm_h.prodMap hm_Nb)).aestronglyMeasurable) B
      (Filter.Eventually.of_forall fun ω ↦ hbdd _)
  change ∫ ω : Ωh × Ωn, G_fn (h ω.1, Nb ω.2) ∂(Ph.prod Pn) =
    ∫ ωh, ∫ nb, G_fn (h ωh, nb)
      ∂(TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) ∂Ph
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ωh ↦ ?_)
  have hm_slice : Measurable fun nb : (Fin Nr × Fin P) → ℂ ↦ G_fn (h ωh, nb) :=
    hm_G.comp (measurable_const.prodMk measurable_id)
  change ∫ ωn, G_fn (h ωh, Nb ωn) ∂Pn = _
  dsimp only
  rw [← hNb.map_eq, integral_map hNb.aemeasurable hm_slice.aestronglyMeasurable]

private theorem branchDetector_branch_integral_eq
    {Ωh Ωn Ωn' : Type*} [MeasurableSpace Ωh] [MeasurableSpace Ωn] [MeasurableSpace Ωn']
    {Ph : Measure Ωh} {Pn : Measure Ωn} {Pn' : Measure Ωn'}
    [IsProbabilityMeasure Ph] [IsProbabilityMeasure Pn] [IsProbabilityMeasure Pn']
    {G Nr P L bbr : ℕ} [NeZero P] {C : Fin G → Matrix (Fin P) (Fin L) ℝ}
    (hC : IsOrthonormalCodeBank C) {𝒜 : Finset ℝ} (h𝒜 : 𝒜.Nonempty)
    (label : BranchState P → (Fin bbr → Bool))
    {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h)
    {N0 : ℝ} (hN0 : 0 ≤ N0)
    {N : Ωn → (Fin Nr × Fin L) → ℂ} (hm_N : Measurable N)
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) Pn)
    {Nb : Ωn' → (Fin Nr × Fin P) → ℂ} (hm_Nb : Measurable Nb)
    (hNb : HasLaw Nb
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) Pn')
    (u : Fin G → CgimGroupState P) (gc : Fin G × Fin 2) :
    ∫ obs, (hammingDist (label (groupStatesToBranchTuple u gc))
        (label (groupStatesToBranchTuple (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) gc)) : ℝ)
        ∂((Ph.prod Pn).map (cgimBlockObservation G Nr P L C h N u)) =
      ∫ obs, (hammingDist (label (groupStatesToBranchTuple u gc))
        (label (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2))) : ℝ)
        ∂((Ph.prod Pn').map (branchObservation G Nr P h Nb (groupStatesToBranchTuple u gc))) := by
  let v : BranchState P := groupStatesToBranchTuple u gc
  let F : ((Fin Nr → ℂ) × (Fin Nr → Fin P → ℂ)) → ℝ :=
    fun obs ↦ (hammingDist (label v) (label (branchGDDetector G 𝒜 h𝒜 obs.1 (Matrix.of obs.2))) : ℝ)
  have hm_F : Measurable F := measurable_comp_branchGDDetector h𝒜
    (fun w ↦ (hammingDist (label v) (label w) : ℝ))
  have hbdd : ∀ obs, ‖F obs‖ ≤ bbr := fun obs ↦ by
    dsimp only [F]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa using (hammingDist_le_card_fintype :
      hammingDist (label v) (label _) ≤ Fintype.card (Fin bbr)) :
      hammingDist (label v) (label _) ≤ bbr)
  have hm_rhs_obs : Measurable (branchObservation G Nr P h Nb v) := by
    rw [show branchObservation G Nr P h Nb v = fun ω ↦
        (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) by
      ext ω <;> simp [branchObservation_def]]
    refine Measurable.prodMk (hm_h.comp measurable_fst)
      (Measurable.of_eval fun r ↦ Measurable.of_eval fun p ↦ ?_)
    rw [show (fun ω : Ωh × Ωn' ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) =
        fun ω ↦ h ω.1 r * (((normBranchAmp G v : ℝ) : ℂ) * if p = v.code then 1 else 0) +
          Nb ω.2 (r, p) by ext ω; simp [noiselessBranchResponse_apply]]
    exact (((measurable_pi_apply r).comp (hm_h.comp measurable_fst)).mul_const _).add
      ((measurable_pi_apply (r, p)).comp (hm_Nb.comp measurable_snd))
  have hRHS_eq :
      ∫ obs, F obs ∂((Ph.prod Pn').map (branchObservation G Nr P h Nb v)) =
        ∫ ωh, ∫ nb : (Fin Nr × Fin P) → ℂ,
          F (h ωh, fun r p ↦ noiselessBranchResponse G (h ωh) v r p + nb (r, p))
          ∂(TauCeti.Probability.properComplexGaussianMeasure 0
            ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) ∂Ph := by
    rw [integral_map hm_rhs_obs.aemeasurable hm_F.aestronglyMeasurable]
    have hfun : (fun ω ↦ F (branchObservation G Nr P h Nb v ω)) =
        fun ω ↦ F (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb ω.2 (r, p)) := by
      ext ω; simp [branchObservation_def]
    rw [hfun]
    exact prod_branch_integral_eq_gaussian hm_h hm_Nb hNb v F hm_F hbdd
  have hm_lhs_det : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      (hammingDist (label v) (label (groupStatesToBranchTuple
        (cgimBlockGDDetector G L 𝒜 h𝒜 C obs) gc)) : ℝ)) :=
    measurable_comp_cgimBlockGDDetector_branch (Nr := Nr) h𝒜 C gc
      (fun w ↦ (hammingDist (label v) (label w) : ℝ))
  rcases gc with ⟨g, c⟩
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hc01 with rfl | rfl
  · let Nb0 : Ωn → (Fin Nr × Fin P) → ℂ := fun ωn rp ↦
      despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g) rp.1 rp.2
    have hNb0 : HasLaw Nb0
        (TauCeti.Probability.properComplexGaussianMeasure 0
          ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) Pn :=
      hasLaw_despreadGroup_slice hC g hN0 hN
    have hm_Nb0 : Measurable Nb0 := Measurable.of_eval fun rp ↦ by
      simp only [Nb0, despreadGroup_apply]
      exact Finset.measurable_sum _ fun l _ ↦
        ((measurable_pi_apply (rp.1, l)).comp hm_N).mul_const _
    have hmatch : (fun ω : Ωh × Ωn ↦
        (hammingDist (label v) (label (groupStatesToBranchTuple
          (cgimBlockGDDetector G L 𝒜 h𝒜 C
            (cgimBlockObservation G Nr P L C h N u ω)) (g, 0))) : ℝ)) =
        fun ω ↦ F (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb0 ω.2 (r, p)) := by
      ext ω
      dsimp only [F]
      rw [groupStatesToBranchTuple_cgimBlockGDDetector]
      simp only [↓reduceIte]
      have hfst : (cgimBlockObservation G Nr P L C h N u ω).1 = h ω.1 := rfl
      suffices hdet : branchGDDetector G 𝒜 h𝒜 (h ω.1)
          (despreadGroup (Matrix.of (cgimBlockObservation G Nr P L C h N u ω).2) (C g)) =
        branchGDDetector G 𝒜 h𝒜 (h ω.1)
          (Matrix.of fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb0 ω.2 (r, p)) by
        rw [hfst, hdet]
      have hrec := despreadGroup_cgimReceivedBlock hC (h ω.1) u
        (Matrix.of fun r' l' ↦ N ω.2 (r', l')) g
      have hobs_mat : Matrix.of (cgimBlockObservation G Nr P L C h N u ω).2 =
          cgimReceivedBlock (h ω.1) (cgimTransmitSignal C u)
            (Matrix.of fun r' l' ↦ N ω.2 (r', l')) := by
        ext r l; rfl
      have hbr : Matrix.of (fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb0 ω.2 (r, p)) =
          noiselessBranchResponse G (h ω.1) v +
            despreadGroup (Matrix.of fun r' l' ↦ N ω.2 (r', l')) (C g) := by
        ext r p; simp [Nb0]
      rw [hobs_mat, hrec, hbr]
      have hv0 : v = ⟨(u g).pI, (u g).aI⟩ := by simp [v, groupStatesToBranchTuple]
      refine branchGDDetector_eq_of_mf_re_eq 𝒜 h𝒜 (h ω.1) _ _ fun p ↦ ?_
      rw [hv0]
      exact matchedFilterOutput_re_despread_I (h ω.1) (u g) _ p
    rw [integral_map (measurable_cgimBlockObservation G Nr P L C hm_h hm_N u).aemeasurable
        hm_lhs_det.aestronglyMeasurable, hmatch,
      prod_branch_integral_eq_gaussian hm_h hm_Nb0 hNb0 v F hm_F hbdd, ← hRHS_eq]
  · let Nb1 : Ωn → (Fin Nr × Fin P) → ℂ := fun ωn rp ↦
      (-Complex.I) * despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g) rp.1 rp.2
    have hNb1 : HasLaw Nb1
        (TauCeti.Probability.properComplexGaussianMeasure 0
          ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P) (Fin Nr × Fin P) ℂ))) Pn :=
      hasLaw_negI_despreadGroup_slice hC g hN0 hN
    have hm_Nb1 : Measurable Nb1 := Measurable.of_eval fun rp ↦ by
      simp only [Nb1, despreadGroup_apply]
      exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
        ((measurable_pi_apply (rp.1, l)).comp hm_N).mul_const _)
    have hmatch : (fun ω : Ωh × Ωn ↦
        (hammingDist (label v) (label (groupStatesToBranchTuple
          (cgimBlockGDDetector G L 𝒜 h𝒜 C
            (cgimBlockObservation G Nr P L C h N u ω)) (g, 1))) : ℝ)) =
        fun ω ↦ F (h ω.1, fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb1 ω.2 (r, p)) := by
      ext ω
      dsimp only [F]
      rw [groupStatesToBranchTuple_cgimBlockGDDetector,
        ite_eq_right_iff.mpr fun h0 ↦ by dsimp at h0; omega]
      have hfst : (cgimBlockObservation G Nr P L C h N u ω).1 = h ω.1 := rfl
      suffices hdet : branchGDDetector G 𝒜 h𝒜 (h ω.1)
          ((-Complex.I) • despreadGroup
            (Matrix.of (cgimBlockObservation G Nr P L C h N u ω).2) (C g)) =
        branchGDDetector G 𝒜 h𝒜 (h ω.1)
          (Matrix.of fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb1 ω.2 (r, p)) by
        rw [hfst, hdet]
      have hrec := despreadGroup_cgimReceivedBlock hC (h ω.1) u
        (Matrix.of fun r' l' ↦ N ω.2 (r', l')) g
      have hobs_mat : Matrix.of (cgimBlockObservation G Nr P L C h N u ω).2 =
          cgimReceivedBlock (h ω.1) (cgimTransmitSignal C u)
            (Matrix.of fun r' l' ↦ N ω.2 (r', l')) := by
        ext r l; rfl
      have hbr : Matrix.of (fun r p ↦ noiselessBranchResponse G (h ω.1) v r p + Nb1 ω.2 (r, p)) =
          noiselessBranchResponse G (h ω.1) v +
            (-Complex.I) • despreadGroup (Matrix.of fun r' l' ↦ N ω.2 (r', l')) (C g) := by
        ext r p; simp [Nb1]
      rw [hobs_mat, hrec, hbr]
      have hv1 : v = ⟨(u g).pQ, (u g).aQ⟩ := by
        dsimp only [v, groupStatesToBranchTuple]
        rw [ite_eq_right_iff.mpr fun h0 ↦ by omega]
      refine branchGDDetector_eq_of_mf_re_eq 𝒜 h𝒜 (h ω.1) _ _ fun p ↦ ?_
      rw [matchedFilterOutput_re_negI, hv1]
      exact matchedFilterOutput_im_despread_Q (h ω.1) (u g) _ p
    rw [integral_map (measurable_cgimBlockObservation G Nr P L C hm_h hm_N u).aemeasurable
        hm_lhs_det.aestronglyMeasurable, hmatch,
      prod_branch_integral_eq_gaussian hm_h hm_Nb1 hNb1 v F hm_F hbdd, ← hRHS_eq]

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert b t' hb ih =>
        simp only [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b t')).add
          (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s')
      have hs_int : ∀ i ∈ s', Integrable (f i) μ :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add ha_int (hsum_int s' hs_int), ih hs_int]

/-- **Exact equivalence between full multi-group CGIM block BER and representative single-branch
BER (`CGIM.tex:295–296`)**: under an orthonormal spreading-code bank `C`, i.i.d. centered proper
complex Gaussian noise `N ~ 𝒞𝒩(0, N₀ I_{N_r × L})`, and arbitrary fading law `h` on `(P_h × P_n)`,
the average bit error rate across all `2 G` branches of every `G`-group CGIM block equals the
single-branch BER `branchBER` of `branchGDDetector`. -/
theorem cgimBlockBER_eq_branchBER
    {Ωh Ωn Ωn' : Type*} [MeasurableSpace Ωh] [MeasurableSpace Ωn] [MeasurableSpace Ωn']
    {Ph : Measure Ωh} {Pn : Measure Ωn} {Pn' : Measure Ωn'}
    [IsProbabilityMeasure Ph] [IsProbabilityMeasure Pn] [IsProbabilityMeasure Pn']
    {G Nr P_dim L bbr : ℕ} (hG : 0 < G) [NeZero P_dim]
    {C : Fin G → Matrix (Fin P_dim) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (label : BranchState P_dim → (Fin bbr → Bool))
    {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h)
    {N0 : ℝ} (hN0 : 0 ≤ N0)
    {N : Ωn → (Fin Nr × Fin L) → ℂ} (hm_N : Measurable N)
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) Pn)
    {Nb : Ωn' → (Fin Nr × Fin P_dim) → ℂ} (hm_Nb : Measurable Nb)
    (hNb : HasLaw Nb
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ))) Pn') :
    cgimBlockBER (cgimBlockStates G P_dim 𝒜) label
        (fun u ↦ (Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u))
        (cgimBlockGDDetector G L 𝒜 hA.nonempty C) =
      branchBER (branchStatesOfAlphabet P_dim 𝒜) label
        (fun v ↦ (Ph.prod Pn').map (branchObservation G Nr P_dim h Nb v))
        (fun obs ↦ branchGDDetector G 𝒜 hA.nonempty obs.1 (Matrix.of obs.2)) := by
  let states := branchStatesOfAlphabet P_dim 𝒜
  let blockStates := cgimBlockStates G P_dim 𝒜
  let E_br : BranchState P_dim → ℝ := fun v ↦
    ∫ obs, (hammingDist (label v)
      (label (branchGDDetector G 𝒜 hA.nonempty obs.1 (Matrix.of obs.2))) : ℝ)
      ∂((Ph.prod Pn').map (branchObservation G Nr P_dim h Nb v))
  have hint_branch : ∀ u (gc : Fin G × Fin 2),
      Integrable (fun obs ↦ (hammingDist (label (groupStatesToBranchTuple u gc))
        (label (groupStatesToBranchTuple
          (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs) gc)) : ℝ))
        ((Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u)) := by
    intro u gc
    have hm_gc := measurable_comp_cgimBlockGDDetector_branch (Nr := Nr) hA.nonempty C gc
      (fun w ↦ (hammingDist (label (groupStatesToBranchTuple u gc)) (label w) : ℝ))
    have : IsProbabilityMeasure ((Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u)) :=
      ⟨by rw [Measure.map_apply (measurable_cgimBlockObservation G Nr P_dim L C hm_h hm_N u)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Integrable.of_bound hm_gc.aestronglyMeasurable bbr
      (Filter.Eventually.of_forall fun obs ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa using (hammingDist_le_card_fintype :
      hammingDist (label _) (label _) ≤ Fintype.card (Fin bbr)) :
      hammingDist (label _) (label _) ≤ bbr)
  have hsum :
      ∑ u ∈ blockStates,
        ∫ obs, (hammingDist (cgimBlockLabel label u)
          (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs)) : ℝ)
          ∂((Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u)) =
      ((2 * G : ℕ) : ℝ) * ((states.card ^ (2 * G - 1) : ℕ) : ℝ) * ∑ v ∈ states, E_br v := by
    have hsplit : ∀ u ∈ blockStates,
        ∫ obs, (hammingDist (cgimBlockLabel label u)
          (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs)) : ℝ)
          ∂((Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u)) =
        ∑ gc : Fin G × Fin 2, E_br (groupStatesToBranchTuple u gc) := by
      intro u _
      have heq_fn : (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
          (hammingDist (cgimBlockLabel label u)
            (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs)) : ℝ)) =
          fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦ ∑ gc : Fin G × Fin 2,
            (hammingDist (label (groupStatesToBranchTuple u gc))
              (label (groupStatesToBranchTuple
                (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs) gc)) : ℝ) := by
        ext obs; rw [hammingDist_cgimBlockLabel]; push_cast; rfl
      rw [heq_fn, integral_finset_sum_real _ Finset.univ _ fun gc _ ↦ hint_branch u gc]
      refine Finset.sum_congr rfl fun gc _ ↦ ?_
      exact branchDetector_branch_integral_eq hC hA.nonempty label hm_h hN0 hm_N hN hm_Nb hNb u gc
    calc
      ∑ u ∈ blockStates,
          ∫ obs, (hammingDist (cgimBlockLabel label u)
            (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs)) : ℝ)
            ∂((Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u))
        = ∑ u ∈ blockStates, ∑ gc : Fin G × Fin 2, E_br (groupStatesToBranchTuple u gc) :=
          Finset.sum_congr rfl hsplit
      _ = ∑ gc : Fin G × Fin 2, ∑ u ∈ blockStates, E_br (groupStatesToBranchTuple u gc) :=
          Finset.sum_comm
      _ = ∑ _gc : Fin G × Fin 2,
            ((states.card ^ (2 * G - 1) : ℕ) : ℝ) * ∑ v ∈ states, E_br v := by
          refine Finset.sum_congr rfl fun gc _ ↦ sum_cgimBlockStates_branch 𝒜 gc E_br
      _ = ((2 * G : ℕ) : ℝ) * ((states.card ^ (2 * G - 1) : ℕ) : ℝ) * ∑ v ∈ states, E_br v := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  rw [cgimBlockBER_def, branchBER_def, hsum, card_cgimBlockStates]
  by_cases hbbr : bbr = 0
  · subst hbbr; simp
  · have hstates_pos : 0 < (branchStatesOfAlphabet P_dim 𝒜).card :=
      (branchStatesOfAlphabet_nonempty (P := P_dim) hA.nonempty).card_pos
    have hpow : (branchStatesOfAlphabet P_dim 𝒜).card ^ (2 * G) =
        (branchStatesOfAlphabet P_dim 𝒜).card *
          (branchStatesOfAlphabet P_dim 𝒜).card ^ (2 * G - 1) := by
      have h1 : 1 ≤ 2 * G := by omega
      conv_lhs => rw [← Nat.sub_add_cancel h1, pow_add, pow_one, Nat.mul_comm]
    rw [hpow]
    dsimp only [states, E_br]
    have hsc_ne : ((branchStatesOfAlphabet P_dim 𝒜).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hstates_pos.ne'
    have hpow_ne : (((branchStatesOfAlphabet P_dim 𝒜).card ^ (2 * G - 1) : ℕ) : ℝ) ≠ 0 :=
      by positivity
    have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
    have hbbr_ne : (bbr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbbr
    push_cast
    field_simp [hsc_ne, hpow_ne, hG_ne, hbbr_ne]

/-- **Block-level fading-averaged BER union bound (`CGIM.tex` Eq. (16) & lines 295–296)**:
for any `G`-group CGIM system over an orthonormal code bank and symmetric zero-free PAM alphabet,
the exact full-block CGIM bit error rate of `cgimBlockGDDetector` satisfies the bit-weighted
full-pair branch union bound. -/
theorem cgimBlockBER_le_fading_unionBound
    {Ωh Ωn : Type*} [MeasurableSpace Ωh] [MeasurableSpace Ωn]
    {Ph : Measure Ωh} {Pn : Measure Ωn} [IsProbabilityMeasure Ph] [IsProbabilityMeasure Pn]
    {G Nr P_dim L bbr : ℕ} (hG : 0 < G) [NeZero P_dim]
    {C : Fin G → Matrix (Fin P_dim) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (label : BranchState P_dim → (Fin bbr → Bool))
    {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h) (hh_pos : ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh))
    {N0 : ℝ} (hN0 : 0 < N0) {N : Ωn → (Fin Nr × Fin L) → ℂ} (hm_N : Measurable N)
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) Pn) :
    cgimBlockBER (cgimBlockStates G P_dim 𝒜) label
        (fun u ↦ (Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u))
        (cgimBlockGDDetector G L 𝒜 hA.nonempty C) ≤
      branchBERUnionBound (branchStatesOfAlphabet P_dim 𝒜) label
        (fun v v' ↦ unconditionalPEP (fun ωh ↦ mrcChannelGain (h ωh)) Ph N0
          (branchSquaredDistance G v v')) := by
  let g₀ : Fin G := ⟨0, hG⟩
  let Nb_witness : Ωn → (Fin Nr × Fin P_dim) → ℂ := fun ωn rp ↦
    despreadGroup (Matrix.of fun r' l' ↦ N ωn (r', l')) (C g₀) rp.1 rp.2
  have hm_Nb : Measurable Nb_witness := Measurable.of_eval fun rp ↦ by
    simp only [Nb_witness, despreadGroup_apply]
    exact Finset.measurable_sum _ fun l _ ↦ ((measurable_pi_apply (rp.1, l)).comp hm_N).mul_const _
  have hNb : HasLaw Nb_witness
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin P_dim) (Fin Nr × Fin P_dim) ℂ))) Pn :=
    hasLaw_despreadGroup_slice hC g₀ hN0.le hN
  rw [cgimBlockBER_eq_branchBER hG hC hA label hm_h hN0.le hm_N hN hm_Nb hNb]
  exact branchBER_le_fading_unionBound hG hA label hm_h hh_pos hN0 hm_Nb hNb

/-- **Joint ML equivalence at the BER level (`Corollary 1`)**: any measurable joint block-wise ML
detector `det_ml` minimizing `jointMLObjective` over `cgimGroupCandidateSet P_dim 𝒜` agrees almost
surely with `cgimBlockGDDetector` under `N ~ 𝒞𝒩(0, N₀ I)` (`N₀ > 0`, `‖h‖₂² > 0` a.s.), hence
attains the exact same multi-group block BER (and single-branch BER) and satisfies the same
fading-averaged union bound. -/
theorem cgimBlockBER_eq_of_isJointMLMinimizer
    {Ωh Ωn : Type*} [MeasurableSpace Ωh] [MeasurableSpace Ωn]
    {Ph : Measure Ωh} {Pn : Measure Ωn} [IsProbabilityMeasure Pn]
    {G Nr P_dim L bbr : ℕ} (hG : 0 < G) [NeZero P_dim]
    {C : Fin G → Matrix (Fin P_dim) (Fin L) ℝ} (hC : IsOrthonormalCodeBank C)
    {𝒜 : Finset ℝ} (hA : IsSymmetricZeroFreeAlphabet 𝒜)
    (label : BranchState P_dim → (Fin bbr → Bool))
    {h : Ωh → Fin Nr → ℂ} (hm_h : Measurable h) (hh_pos : ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (h ωh))
    {N0 : ℝ} (hN0 : 0 < N0) {N : Ωn → (Fin Nr × Fin L) → ℂ} (hm_N : Measurable N)
    (hN : HasLaw N
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((N0 : ℂ) • (1 : Matrix (Fin Nr × Fin L) (Fin Nr × Fin L) ℂ))) Pn)
    (det_ml : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) → Fin G → CgimGroupState P_dim)
    (hdet_meas : ∀ w ∈ cgimBlockStates G P_dim 𝒜, MeasurableSet (det_ml ⁻¹' {w}))
    (hml : ∀ obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ),
      IsJointMLMinimizer obs.1 C (Matrix.of obs.2) (fun _ ↦ cgimGroupCandidateSet P_dim 𝒜)
        (det_ml obs)) :
    cgimBlockBER (cgimBlockStates G P_dim 𝒜) label
        (fun u ↦ (Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u)) det_ml =
      cgimBlockBER (cgimBlockStates G P_dim 𝒜) label
        (fun u ↦ (Ph.prod Pn).map (cgimBlockObservation G Nr P_dim L C h N u))
        (cgimBlockGDDetector G L 𝒜 hA.nonempty C) := by
  classical
  have hm_ml_fn : ∀ u : Fin G → CgimGroupState P_dim,
      Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
        (hammingDist (cgimBlockLabel label u) (cgimBlockLabel label (det_ml obs)) : ℝ)) := by
    intro u
    have heq : (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
        (hammingDist (cgimBlockLabel label u) (cgimBlockLabel label (det_ml obs)) : ℝ)) =
        fun obs ↦ ∑ w ∈ cgimBlockStates G P_dim 𝒜,
          if det_ml obs = w then
            (hammingDist (cgimBlockLabel label u) (cgimBlockLabel label w) : ℝ)
          else 0 := by
      ext obs
      have hmem : det_ml obs ∈ cgimBlockStates G P_dim 𝒜 :=
        (mem_cgimBlockStates_iff _).mpr ((isJointMLMinimizer_def _ _ _ _ _).mp (hml obs)).1
      rw [Finset.sum_eq_single (det_ml obs)]
      · simp
      · intro w _ hw
        simp [Ne.symm hw]
      · intro hnot
        exact absurd hmem hnot
    rw [heq]
    exact Finset.measurable_sum _ fun w hw ↦
      Measurable.ite (hdet_meas w hw) measurable_const measurable_const
  have hagree_set : MeasurableSet
      {obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) |
        det_ml obs = cgimBlockGDDetector G L 𝒜 hA.nonempty C obs} := by
    have heq : {obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) |
          det_ml obs = cgimBlockGDDetector G L 𝒜 hA.nonempty C obs} =
        ⋃ w ∈ cgimBlockStates G P_dim 𝒜,
          (det_ml ⁻¹' {w}) ∩ (cgimBlockGDDetector (Nr := Nr) G L 𝒜 hA.nonempty C ⁻¹' {w}) := by
      ext obs
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      refine ⟨fun hobs ↦ ⟨cgimBlockGDDetector G L 𝒜 hA.nonempty C obs,
        cgimBlockGDDetector_mem G L 𝒜 hA.nonempty C obs, hobs, rfl⟩, ?_⟩
      rintro ⟨w, _, h1, h2⟩; exact h1.trans h2.symm
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun w hw ↦
      (hdet_meas w hw).inter
        (measurableSet_cgimBlockGDDetector_preimage (Nr := Nr) hA.nonempty C w)
  rw [cgimBlockBER_def, cgimBlockBER_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hm_obs := measurable_cgimBlockObservation G Nr P_dim L C hm_h hm_N u
  have hm_gd : Measurable (fun obs : (Fin Nr → ℂ) × (Fin Nr → Fin L → ℂ) ↦
      (hammingDist (cgimBlockLabel label u)
        (cgimBlockLabel label (cgimBlockGDDetector G L 𝒜 hA.nonempty C obs)) : ℝ)) :=
    measurable_cgimBlockBitErrors hA.nonempty C label u
  rw [integral_map hm_obs.aemeasurable (hm_ml_fn u).aestronglyMeasurable,
    integral_map hm_obs.aemeasurable hm_gd.aestronglyMeasurable]
  have hae : ∀ᵐ ω ∂(Ph.prod Pn),
      det_ml (cgimBlockObservation G Nr P_dim L C h N u ω) =
        cgimBlockGDDetector G L 𝒜 hA.nonempty C (cgimBlockObservation G Nr P_dim L C h N u ω) := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [hh_pos] with ωh hωh
      have hne0 : h ωh ≠ 0 := by
        intro hz
        have : mrcChannelGain (h ωh) = 0 := by rw [mrcChannelGain_def, hz]; simp
        linarith
      filter_upwards [corollary_1_gd_ml_almost_surely hC hA hG hN0 hne0
        (cgimTransmitSignal C u) hN] with ωn hcor
      have hobs_mat : Matrix.of (cgimBlockObservation G Nr P_dim L C h N u (ωh, ωn)).2 =
          cgimReceivedBlock (h ωh) (cgimTransmitSignal C u)
            (Matrix.of fun r l ↦ N ωn (r, l)) := by
        ext r l; rfl
      have hobs_gd : ∀ g : Fin G,
          IsGDGroupDecision (∑ r : Fin Nr, ‖h ωh r‖ ^ 2) G 𝒜
            (matchedFilterOutput (h ωh)
              (despreadGroup (cgimReceivedBlock (h ωh) (cgimTransmitSignal C u)
                (Matrix.of fun r l ↦ N ωn (r, l))) (C g)))
            (cgimBlockGDDetector G L 𝒜 hA.nonempty C
              (cgimBlockObservation G Nr P_dim L C h N u (ωh, ωn)) g) := fun g ↦ by
        rw [cgimBlockGDDetector_def]
        dsimp only
        rw [mrcChannelGain_def, hobs_mat]
        exact isGDGroupDecision_gdGroupDecision (∑ r : Fin Nr, ‖h ωh r‖ ^ 2) G 𝒜
          hA.nonempty (matchedFilterOutput (h ωh) (despreadGroup
            (cgimReceivedBlock (h ωh) (cgimTransmitSignal C u) (Matrix.of fun r l ↦ N ωn (r, l)))
            (C g)))
      have huniq := (hcor (cgimBlockGDDetector G L 𝒜 hA.nonempty C
        (cgimBlockObservation G Nr P_dim L C h N u (ωh, ωn)))).mp hobs_gd
      rw [isUniqueJointMLMinimizer_def] at huniq
      have hmin := (isJointMLMinimizer_def _ _ _ _ _).mp
        (hml (cgimBlockObservation G Nr P_dim L C h N u (ωh, ωn)))
      change (∀ g : Fin G,
        det_ml (cgimBlockObservation G Nr P_dim L C h N u (ωh, ωn)) g ∈
          cgimGroupCandidateSet P_dim 𝒜) ∧ _ at hmin
      rw [hobs_mat] at hmin
      by_contra hne
      have hlt := huniq.2 _ hmin.1 hne
      have hle := hmin.2 _ huniq.1
      exact not_lt_of_ge hle hlt
    · have heq_set :
          {ω : Ωh × Ωn |
            det_ml (cgimBlockObservation G Nr P_dim L C h N u ω) =
              cgimBlockGDDetector G L 𝒜 hA.nonempty C
                (cgimBlockObservation G Nr P_dim L C h N u ω)} =
            (cgimBlockObservation G Nr P_dim L C h N u) ⁻¹'
              {obs | det_ml obs = cgimBlockGDDetector G L 𝒜 hA.nonempty C obs} := by
        ext ω; rfl
      rw [heq_set]
      exact hm_obs hagree_set
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [hω]

/-! ### Unconditional Non-Vacuity Witness (Section VI `(4, 2, 4)` CGIM Benchmark) -/

example :
    ∃ (Ωh Ωn : Type) (_ : MeasurableSpace Ωh) (_ : MeasurableSpace Ωn)
      (Ph : Measure Ωh) (Pn : Measure Ωn) (_ : IsProbabilityMeasure Ph)
      (_ : IsProbabilityMeasure Pn) (h : Ωh → Fin 3 → ℂ) (N : Ωn → (Fin 3 × Fin 8) → ℂ),
      let C := hadamardCodeBank 3 4 2 (by decide)
      let 𝒜 := unitEnergyPamAlphabet 1
      let label : BranchState 2 → Fin 2 → Bool :=
        fun v j ↦ if j = 0 then decide (v.code = 1) else decide (0 < v.amp)
      cgimBlockBER (cgimBlockStates 4 2 𝒜) label
          (fun u ↦ (Ph.prod Pn).map (cgimBlockObservation 4 3 2 8 C h N u))
          (cgimBlockGDDetector 4 8 𝒜
            (isSymmetricZeroFreeAlphabet_unitEnergyPamAlphabet (by decide)).nonempty C) ≤
        branchBERUnionBound (branchStatesOfAlphabet 2 𝒜) label
          (fun v v' ↦ unconditionalPEP (fun ωh ↦ mrcChannelGain (h ωh)) Ph (1 / 2)
            (branchSquaredDistance 4 v v')) := by
  let Ph : Measure (Fin 3 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let Pn : Measure ((Fin 3 × Fin 8) → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0
      (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℂ))
  have hC : IsOrthonormalCodeBank (hadamardCodeBank 3 4 2 (by decide)) :=
    ((isHadamardCodeBank_def _).mp (isHadamardCodeBank_hadamardCodeBank 3 4 2 (by decide))).1
  have hA : IsSymmetricZeroFreeAlphabet (unitEnergyPamAlphabet 1) :=
    isSymmetricZeroFreeAlphabet_unitEnergyPamAlphabet (by decide)
  have hh_pos : ∀ᵐ ωh ∂Ph, 0 < mrcChannelGain (id ωh) :=
    ae_mrcChannelGain_pos_rayleigh (by decide : 0 < 3) ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨Fin 3 → ℂ, (Fin 3 × Fin 8) → ℂ, inferInstance, inferInstance, Ph, Pn,
    inferInstance, inferInstance, id, id, ?_⟩
  exact cgimBlockBER_le_fading_unionBound (by decide : 0 < 4) hC hA _ measurable_id hh_pos
    (by norm_num : (0 : ℝ) < 1 / 2) measurable_id ⟨aemeasurable_id, Measure.map_id⟩

end Papers.arxiv_2608_24642

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2608_24642.cgimGroupStatesOfAlphabet Papers.arxiv_2608_24642.cgimBlockStates
  Papers.arxiv_2608_24642.branchTupleToGroupStates Papers.arxiv_2608_24642.groupStatesToBranchTuple
  Papers.arxiv_2608_24642.cgimBlockLabel Papers.arxiv_2608_24642.cgimBlockBER
  Papers.arxiv_2608_24642.cgimBlockObservation Papers.arxiv_2608_24642.cgimBlockGDDetector

end
