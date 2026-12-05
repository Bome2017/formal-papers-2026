module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Existence of an infinite family
   of substrates satisfying all the postulates of integrated information theory, exclusion
   included, with arbitrarily large integrated information", arXiv:2610.02219 (v1),
   https://arxiv.org/abs/2610.02219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.IntegratedInformation
public import Papers.arxiv_2610_02219.CycleSubstrate
public import Papers.arxiv_2610_02219.ArcRepertoires

/-!
# Distinctions and Contiguous Arcs of the Window-3 Cycle

Formalization of Section 6 (`prop:arcsare` and `prop:onlyarcs`) of A. Mayeux, *Existence of an
infinite family of substrates satisfying all the postulates of integrated information theory,
exclusion included, with arbitrarily large integrated information* (arXiv:2610.02219v1).

## Main declarations

- `Papers.arxiv_2610_02219.causeDetMechSet`,
  `Papers.arxiv_2610_02219.mechCauseRep_circNet_allOnes`,
  `Papers.arxiv_2610_02219.intrinsicDiff_mechCauseRep_circNet_allOnes`,
  `Papers.arxiv_2610_02219.isMaxPurviewState_cause_allOnes`,
  `Papers.arxiv_2610_02219.biUnion_circWindow_subset_of_pos_mechPhiCausePurview`,
  `Papers.arxiv_2610_02219.one_div_two_pow_le_mechPhiCausePurview_arc`: Closed-form Bayesian
  cause repertoires and cause bipartition bounds on $\mathscr{A}_N$ at the all-ones state.
- `Papers.arxiv_2610_02219.isDistinctionMech_arc`: Every contiguous arc of length parameter
  $L \ge 3$ is a distinction mechanism of $\mathscr{A}_N$ at the all-ones state when $N \ge 3$ and
  $3 \nmid N$ (`prop:arcsare`).
- `Papers.arxiv_2610_02219.mem_support_of_isCongruentMaxPair_arc`,
  `Papers.arxiv_2610_02219.one_div_two_pow_le_mechPhiD_arc`: Every congruent maximizing purview
  support of an arc of length parameter $L \ge 3$ contains every unit of the arc in state `true`,
  and its mechanism integrated information satisfies $\varphi_d \ge (1/2)^N$.
- `Papers.arxiv_2610_02219.isDistinctionMech_iff_arc`,
  `Papers.arxiv_2610_02219.card_distinctionMechs_circNet`: Complete classification and exact
  count $N(N - 3) + 1$ of all distinction mechanisms of $\mathscr{A}_N$ at the all-ones state for
  $N \ge 4$ with $3 \nmid N$ (`prop:onlyarcs`).
-/

public section

namespace Papers.arxiv_2610_02219

/-! ### 3. Cause Repertoire and Cause Bipartition Criterion -/

/-- Mechanism units `i ∈ M` whose 3-unit dependency window is contained in candidate cause
purview `Z`. -/
def causeDetMechSet (N : ℕ) (M Z : Finset (ZMod N)) : Finset (ZMod N) :=
  M.filter fun i ↦ circWindow N i ⊆ Z

/-- Definitional unfolding of `causeDetMechSet`. -/
theorem causeDetMechSet_def (N : ℕ) (M Z : Finset (ZMod N)) :
    causeDetMechSet N M Z = M.filter fun i ↦ circWindow N i ⊆ Z := by
  unfold causeDetMechSet; rfl

/-- Membership characterization for `causeDetMechSet`. -/
@[simp, grind =]
theorem mem_causeDetMechSet_iff (N : ℕ) (M Z : Finset (ZMod N)) (i : ZMod N) :
    i ∈ causeDetMechSet N M Z ↔ i ∈ M ∧ circWindow N i ⊆ Z := by simp [causeDetMechSet_def]

/-- `causeDetMechSet N M Z` is a subset of `M`. -/
theorem causeDetMechSet_subset_M (N : ℕ) (M Z : Finset (ZMod N)) :
    causeDetMechSet N M Z ⊆ M := fun _ h ↦ (mem_causeDetMechSet_iff N M Z _).1 h |>.1

/-- `causeDetMechSet N M Z` is a subset of `Z`. -/
theorem causeDetMechSet_subset_Z (N : ℕ) (M Z : Finset (ZMod N)) :
    causeDetMechSet N M Z ⊆ Z := fun i h ↦
  (mem_causeDetMechSet_iff N M Z i).1 h |>.2 (by simp)

/-- When `circWindow N i` is not contained in `Z`, causal marginalization flattens
`mechUnitCauseLik` to `1 / 2`. -/
theorem mechUnitCauseLik_circNet_of_not_window_subset {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {i : ZMod N} {Z : Finset (ZMod N)} (hnot : ¬ circWindow N i ⊆ Z) (b : Bool) (xZ : Z → Bool) :
    InformationTheory.mechUnitCauseLik (circNet N) i b Z xZ = 1 / 2 := by
  obtain ⟨w, hwW, hwZ⟩ := Finset.not_subset.1 hnot
  rw [InformationTheory.mechUnitCauseLik_def]
  have hsum : ∑ x ∈ InformationTheory.agreeSet Z xZ, (circNet N).unitProb i x b =
      ∑ x ∈ InformationTheory.agreeSet Z xZ,
        if decide (circStep N x i = b) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [unitProb_circNet]; simp only [decide_eq_true_eq]
  rw [hsum]
  refine half_pow_mul_sum_agreeSet_eq_half Z xZ hwZ (fun x ↦ decide (circStep N x i = b))
    fun x ↦ ?_
  rw [circStep_flipAt hN x hwW]
  cases circStep N x i <;> cases b <;> rfl

/-- When `circWindow N i ⊆ Z`, `mechUnitCauseLik` is deterministic (`1` or `0`) according to
`circStep N (BinarySubstrate.extendSubState Z xZ (allOnes N)) i = b`. -/
theorem mechUnitCauseLik_circNet_of_window_subset {N : ℕ} [NeZero N]
    {i : ZMod N} {Z : Finset (ZMod N)} (hw : circWindow N i ⊆ Z) (b : Bool) (xZ : Z → Bool) :
    InformationTheory.mechUnitCauseLik (circNet N) i b Z xZ =
      if circStep N (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) i = b then
        1
      else 0 := by
  let x₀ := InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)
  rw [InformationTheory.mechUnitCauseLik_def, ZMod.card]
  have hsum : ∑ x ∈ InformationTheory.agreeSet Z xZ, (circNet N).unitProb i x b =
      ∑ _x ∈ InformationTheory.agreeSet Z xZ, (if circStep N x₀ i = b then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [InformationTheory.mem_agreeSet_iff] at hx
    rw [unitProb_circNet]
    have hcongr : circStep N x i = circStep N x₀ i := circStep_congr_window N fun z hz ↦ by
      have hzZ : z ∈ Z := hw hz
      dsimp only [x₀]
      rw [hx ⟨z, hzZ⟩, InformationTheory.BinarySubstrate.extendSubState_of_mem Z xZ _ hzZ]
    rw [hcongr]
  rw [hsum, Finset.sum_const, InformationTheory.card_agreeSet, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
  dsimp only [x₀]
  norm_num

/-- Candidate cause configurations `xZ : Z → Bool` whose extension satisfies `circStep = true` on
`causeDetMechSet N M Z`. -/
def causeSolSet (N : ℕ) (M Z : Finset (ZMod N)) : Finset (Z → Bool) :=
  Finset.univ.filter fun xZ ↦
    ∀ i : causeDetMechSet N M Z,
      circStep N (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) i.1 = true

/-- Definitional unfolding of `causeSolSet`. -/
theorem causeSolSet_def (N : ℕ) (M Z : Finset (ZMod N)) :
    causeSolSet N M Z = Finset.univ.filter fun xZ ↦
      ∀ i : causeDetMechSet N M Z,
        circStep N
          (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) i.1 = true := by
  unfold causeSolSet; rfl

/-- The all-`true` configuration on `Z` always belongs to `causeSolSet N M Z`. -/
theorem allOnes_mem_causeSolSet (N : ℕ) (M Z : Finset (ZMod N)) :
    (fun _ : Z ↦ true) ∈ causeSolSet N M Z := by
  rw [causeSolSet_def, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
  have hext :
      InformationTheory.BinarySubstrate.extendSubState Z (fun _ : Z ↦ true) (allOnes N) =
        allOnes N := by
    funext z; by_cases hz : z ∈ Z
    · simp [InformationTheory.BinarySubstrate.extendSubState_of_mem Z _ _ hz]
    · simp [InformationTheory.BinarySubstrate.extendSubState_of_notMem Z _ _ hz]
  rw [hext, circStep_allOnes, allOnes_apply]

/-- Exact formula for `mechCauseRaw` on `circNet N` at the all-ones state. -/
theorem mechCauseRaw_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (M Z : Finset (ZMod N)) (xZ : Z → Bool) :
    InformationTheory.mechCauseRaw (circNet N) M (fun _ ↦ true) Z xZ =
      if xZ ∈ causeSolSet N M Z then (1 / 2 : ℝ) ^ (M \ causeDetMechSet N M Z).card else 0 := by
  classical
  let p : ZMod N → Prop := fun i ↦ circWindow N i ⊆ Z
  let f : ZMod N → ℝ := fun i ↦ InformationTheory.mechUnitCauseLik (circNet N) i true Z xZ
  rw [InformationTheory.mechCauseRaw_def, Finset.univ_eq_attach, Finset.prod_attach M f,
    ← Finset.prod_filter_mul_prod_filter_not (s := M) p f]
  have h1 : ∏ i ∈ M.filter p, f i = if xZ ∈ causeSolSet N M Z then (1 : ℝ) else 0 := by
    by_cases hx : xZ ∈ causeSolSet N M Z
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hx hn)]
      have hsol := (Finset.mem_filter.1 (causeSolSet_def N M Z ▸ hx)).2
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hiD : i ∈ causeDetMechSet N M Z :=
        (mem_causeDetMechSet_iff N M Z i).2 (Finset.mem_filter.1 hi)
      dsimp only [f]
      rw [mechUnitCauseLik_circNet_of_window_subset (Finset.mem_filter.1 hi).2,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hsol ⟨i, hiD⟩) hn)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx)]
      rw [causeSolSet_def, Finset.mem_filter, not_and_or, not_forall] at hx
      rcases hx with hu | ⟨⟨i, hiD⟩, hnot⟩
      · exact False.elim (hu (Finset.mem_univ _))
      · obtain ⟨hiM, hiW⟩ := (mem_causeDetMechSet_iff N M Z i).1 hiD
        have hiF : i ∈ M.filter p := Finset.mem_filter.2 ⟨hiM, hiW⟩
        refine Finset.prod_eq_zero hiF ?_
        dsimp only [f]
        rw [mechUnitCauseLik_circNet_of_window_subset hiW,
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
  have h2 : ∏ i ∈ M.filter (fun i ↦ ¬ p i), f i =
      (1 / 2 : ℝ) ^ (M \ causeDetMechSet N M Z).card := by
    have hset : M.filter (fun i ↦ ¬ p i) = M \ causeDetMechSet N M Z := by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, causeDetMechSet_def, p]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hw ↦ h2 ⟨h1, hw⟩⟩⟩
    rw [hset]
    have hconst : ∀ i ∈ M \ causeDetMechSet N M Z, f i = 1 / 2 := fun i hi ↦ by
      obtain ⟨hiM, hiD⟩ := Finset.mem_sdiff.1 hi
      rw [mem_causeDetMechSet_iff, not_and] at hiD
      exact mechUnitCauseLik_circNet_of_not_window_subset hN (hiD hiM) true xZ
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  rw [h1, h2]; split_ifs <;> ring

/-- Cardinality of `causeSolSet N M Z` equals `2 ^ (Z.card - (causeDetMechSet N M Z).card)` when
`3 ≤ N` and `¬ (3 ∣ N)`. -/
theorem card_causeSolSet {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (M Z : Finset (ZMod N)) :
    (causeSolSet N M Z).card = 2 ^ (Z.card - (causeDetMechSet N M Z).card) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := causeDetMechSet N M Z
  let pad : (Z → ZMod 2) →ₗ[ZMod 2] (ZMod N → ZMod 2) :=
    { toFun := fun v k ↦ if hk : k ∈ Z then v ⟨k, hk⟩ else 0
      map_add' := fun u v ↦ by ext k; by_cases hk : k ∈ Z <;> simp [hk]
      map_smul' := fun c v ↦ by ext k; by_cases hk : k ∈ Z <;> simp [hk] }
  let proj : (ZMod N → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun w i ↦ w i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let T : (Z → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) := proj.comp (circLinMap N |>.comp pad)
  let b0 : ZMod N → ZMod 2 := fun k ↦ if k ∈ Z then 0 else 1
  let b : I → ZMod 2 := proj (circLinMap N b0)
  let F : (Z → Bool) → (I → Bool) := fun xZ i ↦
    circStep N (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) i.1
  have hF : ∀ xZ, InformationTheory.piBoolZModEquiv I (F xZ) =
      T (InformationTheory.piBoolZModEquiv Z xZ) + b := fun xZ ↦ by
    ext i
    have hext : InformationTheory.piBoolZModEquiv (ZMod N)
        (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) =
        pad (InformationTheory.piBoolZModEquiv Z xZ) + b0 := by
      ext k; by_cases hk : k ∈ Z <;> simp [pad, b0, hk]
    change InformationTheory.piBoolZModEquiv (ZMod N)
      (circStep N (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N))) i.1 =
      (circLinMap N (pad (InformationTheory.piBoolZModEquiv Z xZ))) i.1 +
        (circLinMap N b0) i.1
    rw [circStep_linear, hext, map_add, Pi.add_apply]
  have hbij : Function.Bijective (circLinMap N) := by
    have hstep := (circStep_bijective_iff hN).2 h3
    have heq : ⇑(circLinMap N) =
        (InformationTheory.piBoolZModEquiv (ZMod N)) ∘ circStep N ∘
          (InformationTheory.piBoolZModEquiv (ZMod N)).symm := by
      funext u
      have hs := circStep_linear N ((InformationTheory.piBoolZModEquiv (ZMod N)).symm u)
      rw [(InformationTheory.piBoolZModEquiv (ZMod N)).apply_symm_apply] at hs
      exact hs.symm
    rw [heq]
    exact (InformationTheory.piBoolZModEquiv (ZMod N)).bijective.comp
      (hstep.comp (InformationTheory.piBoolZModEquiv (ZMod N)).symm.bijective)
  have hsurj : Function.Surjective T := by
    intro w
    let w' : ZMod N → ZMod 2 := fun k ↦ if hk : k ∈ I then w ⟨k, hk⟩ else 0
    obtain ⟨u', hu'⟩ := hbij.2 w'
    refine ⟨fun z ↦ u' z.1, ?_⟩
    ext i
    have hw_sub : circWindow N i.1 ⊆ Z := (mem_causeDetMechSet_iff N M Z i.1).1 i.2 |>.2
    have hlin_eq : (circLinMap N (pad (fun z : Z ↦ u' z.1))) i.1 = (circLinMap N u') i.1 := by
      have hs1 := circStep_linear N ((InformationTheory.piBoolZModEquiv (ZMod N)).symm
        (pad (fun z : Z ↦ u' z.1)))
      have hs2 := circStep_linear N ((InformationTheory.piBoolZModEquiv (ZMod N)).symm u')
      rw [(InformationTheory.piBoolZModEquiv (ZMod N)).apply_symm_apply] at hs1 hs2
      have hcongr : circStep N ((InformationTheory.piBoolZModEquiv (ZMod N)).symm
          (pad (fun z : Z ↦ u' z.1))) i.1 =
          circStep N ((InformationTheory.piBoolZModEquiv (ZMod N)).symm u') i.1 :=
        circStep_congr_window N fun z hz ↦ by simp [pad, hw_sub hz]
      exact (congrFun hs1 i.1).symm.trans
        ((congrArg InformationTheory.boolZModEquiv hcongr).trans (congrFun hs2 i.1))
    change (circLinMap N (pad (fun z : Z ↦ u' z.1))) i.1 = w i
    rw [hlin_eq, hu']; simp [w', i.2]
  have hfib_all : ∀ y : I → ZMod 2,
      (Finset.univ.filter fun v : Z → ZMod 2 ↦ T v = y).card =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) := by
    intro y; obtain ⟨v₀, hv₀⟩ := hsurj y
    simpa using InformationTheory.card_affine_fiber_zmod_two T 0 y ⟨v₀, by simp [hv₀]⟩
  have hpart : (Finset.univ : Finset (Z → ZMod 2)).card =
      ∑ y ∈ (Finset.univ : Finset (I → ZMod 2)),
        (Finset.univ.filter fun v : Z → ZMod 2 ↦ T v = y).card :=
    Finset.card_eq_sum_card_fiberwise (f := T) fun _ _ ↦ Finset.mem_univ _
  simp_rw [hfib_all, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, nsmul_eq_mul] at hpart
  have hI_le : I.card ≤ Z.card := Finset.card_le_card (causeDetMechSet_subset_Z N M Z)
  have hsplit : 2 ^ Z.card = 2 ^ I.card * 2 ^ (Z.card - I.card) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hpart
  have hker_pow : 2 ^ Module.finrank (ZMod 2) (LinearMap.ker T) = 2 ^ (Z.card - I.card) :=
    (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) I.card) hpart).symm
  have hfilt : causeSolSet N M Z = Finset.univ.filter (fun xZ ↦ F xZ = fun _ ↦ true) := by
    ext xZ
    rw [causeSolSet_def, Finset.mem_filter, Finset.mem_filter]
    simp only [F, funext_iff, Subtype.forall]
    rfl
  rw [hfilt, InformationTheory.card_bool_affine_fiber F T b hF (fun _ ↦ true)
    ⟨fun _ ↦ true, by
      have h1 := allOnes_mem_causeSolSet N M Z
      rw [hfilt, Finset.mem_filter] at h1; exact h1.2⟩, hker_pow]

/-- Normalized cause repertoire `mechCauseRep` on `circNet N` at the all-ones state. -/
theorem mechCauseRep_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (M Z : Finset (ZMod N)) (xZ : Z → Bool) :
    InformationTheory.mechCauseRep (circNet N) M (fun _ ↦ true) Z xZ =
      if xZ ∈ causeSolSet N M Z then
        (1 / 2 : ℝ) ^ (Z.card - (causeDetMechSet N M Z).card)
      else 0 := by
  classical
  rw [InformationTheory.mechCauseRep_def]
  simp_rw [mechCauseRaw_circNet_allOnes hN]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hfilt : Finset.univ.filter (· ∈ causeSolSet N M Z) = causeSolSet N M Z := by ext x; simp
  rw [hfilt, card_causeSolSet hN h3, Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with hx
  · rw [div_mul_eq_div_div, div_right_comm, div_self (pow_ne_zero _ (by norm_num)),
      one_div_pow]
  · exact zero_div _

/-- Product solution set on `Z` induced by a bipartition `π`. -/
def partCauseSolSet {N : ℕ} {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) : Finset (Z → Bool) :=
  Finset.univ.filter fun xZ : Z → Bool ↦
    InformationTheory.restrictSub π.subset_Z_left xZ ∈ causeSolSet N π.M₁ π.Z₁ ∧
    InformationTheory.restrictSub π.subset_Z_right xZ ∈ causeSolSet N π.M₂ π.Z₂

/-- Definitional unfolding of `partCauseSolSet`. -/
theorem partCauseSolSet_def {N : ℕ} {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) :
    partCauseSolSet π = Finset.univ.filter fun xZ : Z → Bool ↦
      InformationTheory.restrictSub π.subset_Z_left xZ ∈ causeSolSet N π.M₁ π.Z₁ ∧
      InformationTheory.restrictSub π.subset_Z_right xZ ∈ causeSolSet N π.M₂ π.Z₂ := by
  unfold partCauseSolSet; rfl

private lemma causeSolSet_subset_partCauseSolSet {N : ℕ} {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) :
    causeSolSet N M Z ⊆ partCauseSolSet π := by
  intro xZ hxZ
  rw [causeSolSet_def, Finset.mem_filter] at hxZ
  rw [partCauseSolSet_def, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [causeSolSet_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    obtain ⟨hiM, hiW⟩ := (mem_causeDetMechSet_iff N π.M₁ π.Z₁ i.1).1 i.2
    have hcongr : circStep N
        (InformationTheory.BinarySubstrate.extendSubState π.Z₁
          (InformationTheory.restrictSub π.subset_Z_left xZ) (allOnes N)) i.1 =
        circStep N (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) i.1 :=
      circStep_congr_window N fun z hz ↦ by
        simp [InformationTheory.BinarySubstrate.extendSubState_of_mem _ _ _ (hiW hz),
          InformationTheory.BinarySubstrate.extendSubState_of_mem _ _ _ (π.subset_Z_left (hiW hz))]
    rw [hcongr]
    exact hxZ.2 ⟨i.1, (mem_causeDetMechSet_iff N M Z i.1).2
      ⟨π.subset_M_left hiM, hiW.trans π.subset_Z_left⟩⟩
  · rw [causeSolSet_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    obtain ⟨hiM, hiW⟩ := (mem_causeDetMechSet_iff N π.M₂ π.Z₂ i.1).1 i.2
    have hcongr : circStep N
        (InformationTheory.BinarySubstrate.extendSubState π.Z₂
          (InformationTheory.restrictSub π.subset_Z_right xZ) (allOnes N)) i.1 =
        circStep N (InformationTheory.BinarySubstrate.extendSubState Z xZ (allOnes N)) i.1 :=
      circStep_congr_window N fun z hz ↦ by
        simp [InformationTheory.BinarySubstrate.extendSubState_of_mem _ _ _ (hiW hz),
          InformationTheory.BinarySubstrate.extendSubState_of_mem _ _ _ (π.subset_Z_right (hiW hz))]
    rw [hcongr]
    exact hxZ.2 ⟨i.1, (mem_causeDetMechSet_iff N M Z i.1).2
      ⟨π.subset_M_right hiM, hiW.trans π.subset_Z_right⟩⟩

private lemma card_partCauseSolSet {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    {M Z : Finset (ZMod N)} (π : InformationTheory.MechBipartition M Z) :
    (partCauseSolSet π).card =
      2 ^ ((Z.card - (causeDetMechSet N π.M₁ π.Z₁).card) -
        (causeDetMechSet N π.M₂ π.Z₂).card) := by
  classical
  have hbij : (partCauseSolSet π).card =
      (causeSolSet N π.M₁ π.Z₁ ×ˢ causeSolSet N π.M₂ π.Z₂).card := by
    refine Finset.card_bij
      (fun xZ _ ↦ (InformationTheory.restrictSub π.subset_Z_left xZ,
        InformationTheory.restrictSub π.subset_Z_right xZ))
      (fun xZ hxZ ↦ by
        rw [partCauseSolSet_def, Finset.mem_filter] at hxZ; exact Finset.mem_product.2 hxZ.2)
      ?_ ?_
    · intro x₁ _ x₂ _ h; funext z
      have hzU : z.1 ∈ π.Z₁ ∪ π.Z₂ := by rw [π.union_Z]; exact z.2
      rcases Finset.mem_union.1 hzU with hz1 | hz2
      · exact congrFun (congrArg Prod.fst h) ⟨z.1, hz1⟩
      · exact congrFun (congrArg Prod.snd h) ⟨z.1, hz2⟩
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      let xZ : Z → Bool := fun z ↦
        if hz1 : z.1 ∈ π.Z₁ then p.1 ⟨z.1, hz1⟩
        else p.2 ⟨z.1, Or.resolve_left (Finset.mem_union.1 (by rw [π.union_Z]; exact z.2)) hz1⟩
      have hx1 : InformationTheory.restrictSub π.subset_Z_left xZ = p.1 := by
        funext z; simp [xZ, z.2]
      have hx2 : InformationTheory.restrictSub π.subset_Z_right xZ = p.2 := by
        funext z
        have hnot1 : z.1 ∉ π.Z₁ := fun hz1 ↦ Finset.disjoint_left.1 π.disjoint_Z hz1 z.2
        simp [xZ, hnot1]
      refine ⟨xZ, partCauseSolSet_def π ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1 ▸ hp1, hx2 ▸ hp2⟩, Prod.ext hx1 hx2⟩
  rw [hbij, Finset.card_product, card_causeSolSet hN h3, card_causeSolSet hN h3, ← pow_add]
  have hZ_card : π.Z₁.card + π.Z₂.card = Z.card := by
    rw [← Finset.card_union_of_disjoint π.disjoint_Z, π.union_Z]
  have hI1 : (causeDetMechSet N π.M₁ π.Z₁).card ≤ π.Z₁.card :=
    Finset.card_le_card (causeDetMechSet_subset_Z N π.M₁ π.Z₁)
  have hI2 : (causeDetMechSet N π.M₂ π.Z₂).card ≤ π.Z₂.card :=
    Finset.card_le_card (causeDetMechSet_subset_Z N π.M₂ π.Z₂)
  congr 1; omega

/-- Partitioned cause repertoire `mechPartCauseRep` on `circNet N` at the all-ones state. -/
theorem mechPartCauseRep_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    {M Z : Finset (ZMod N)} (π : InformationTheory.MechBipartition M Z) (xZ : Z → Bool) :
    InformationTheory.mechPartCauseRep (circNet N) M (fun _ ↦ true) Z π xZ =
      if xZ ∈ partCauseSolSet π then
        (1 / 2 : ℝ) ^ ((Z.card - (causeDetMechSet N π.M₁ π.Z₁).card) -
          (causeDetMechSet N π.M₂ π.Z₂).card)
      else 0 := by
  rw [InformationTheory.mechPartCauseRep_def]
  have h1 : InformationTheory.restrictSub π.subset_M_left (fun _ : M ↦ true) = fun _ ↦ true := rfl
  have h2 : InformationTheory.restrictSub π.subset_M_right (fun _ : M ↦ true) = fun _ ↦ true := rfl
  rw [h1, h2, mechCauseRep_circNet_allOnes hN h3, mechCauseRep_circNet_allOnes hN h3]
  have hZ_card : π.Z₁.card + π.Z₂.card = Z.card := by
    rw [← Finset.card_union_of_disjoint π.disjoint_Z, π.union_Z]
  have hI1 : (causeDetMechSet N π.M₁ π.Z₁).card ≤ π.Z₁.card :=
    Finset.card_le_card (causeDetMechSet_subset_Z N π.M₁ π.Z₁)
  have hI2 : (causeDetMechSet N π.M₂ π.Z₂).card ≤ π.Z₂.card :=
    Finset.card_le_card (causeDetMechSet_subset_Z N π.M₂ π.Z₂)
  have hexp : (π.Z₁.card - (causeDetMechSet N π.M₁ π.Z₁).card) +
      (π.Z₂.card - (causeDetMechSet N π.M₂ π.Z₂).card) =
      (Z.card - (causeDetMechSet N π.M₁ π.Z₁).card) - (causeDetMechSet N π.M₂ π.Z₂).card := by
    omega
  by_cases h12 : xZ ∈ partCauseSolSet π
  · obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.1 (partCauseSolSet_def π ▸ h12)).2
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp1 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hp2 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h12 hn), ← pow_add, hexp]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h12)]
    have hnot : ¬ (InformationTheory.restrictSub π.subset_Z_left xZ ∈ causeSolSet N π.M₁ π.Z₁ ∧
        InformationTheory.restrictSub π.subset_Z_right xZ ∈ causeSolSet N π.M₂ π.Z₂) :=
      fun h ↦ h12 (partCauseSolSet_def π ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    by_cases hp1 : InformationTheory.restrictSub π.subset_Z_left xZ ∈ causeSolSet N π.M₁ π.Z₁
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (fun hp2 ↦ hnot ⟨hp1, hp2⟩)), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hp1), zero_mul]

/-- Exact closed form for `intrinsicDiff` between `mechCauseRep` and `mechPartCauseRep` on
`circNet N` at the all-ones state. -/
theorem intrinsicDiff_mechCauseRep_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (M Z : Finset (ZMod N)) (π : InformationTheory.MechBipartition M Z) :
    InformationTheory.intrinsicDiff
        (InformationTheory.mechCauseRep (circNet N) M (fun _ ↦ true) Z)
        (InformationTheory.mechPartCauseRep (circNet N) M (fun _ ↦ true) Z π) =
      (1 / 2 : ℝ) ^ (Z.card - (causeDetMechSet N M Z).card) *
        (((causeDetMechSet N M Z).card -
          ((causeDetMechSet N π.M₁ π.Z₁).card + (causeDetMechSet N π.M₂ π.Z₂).card) : ℕ) : ℝ) := by
  have hsub_I : causeDetMechSet N π.M₁ π.Z₁ ∪ causeDetMechSet N π.M₂ π.Z₂ ⊆
      causeDetMechSet N M Z := fun i hi ↦ by
    rcases Finset.mem_union.1 hi with h1 | h2
    · obtain ⟨hiM, hiW⟩ := (mem_causeDetMechSet_iff N π.M₁ π.Z₁ i).1 h1
      exact (mem_causeDetMechSet_iff N M Z i).2 ⟨π.subset_M_left hiM, hiW.trans π.subset_Z_left⟩
    · obtain ⟨hiM, hiW⟩ := (mem_causeDetMechSet_iff N π.M₂ π.Z₂ i).1 h2
      exact (mem_causeDetMechSet_iff N M Z i).2 ⟨π.subset_M_right hiM, hiW.trans π.subset_Z_right⟩
  have hdisj_I : Disjoint (causeDetMechSet N π.M₁ π.Z₁) (causeDetMechSet N π.M₂ π.Z₂) :=
    Finset.disjoint_left.2 fun i h1 h2 ↦
      Finset.disjoint_left.1 π.disjoint_M (causeDetMechSet_subset_M N π.M₁ π.Z₁ h1)
        (causeDetMechSet_subset_M N π.M₂ π.Z₂ h2)
  have hI_le : (causeDetMechSet N π.M₁ π.Z₁).card + (causeDetMechSet N π.M₂ π.Z₂).card ≤
      (causeDetMechSet N M Z).card := by
    rw [← Finset.card_union_of_disjoint hdisj_I]; exact Finset.card_le_card hsub_I
  have hI_le_Z : (causeDetMechSet N M Z).card ≤ Z.card :=
    Finset.card_le_card (causeDetMechSet_subset_Z N M Z)
  have hcast : (((Z.card - (causeDetMechSet N π.M₁ π.Z₁).card) -
      (causeDetMechSet N π.M₂ π.Z₂).card : ℕ) : ℝ) -
      ((Z.card - (causeDetMechSet N M Z).card : ℕ) : ℝ) =
      (((causeDetMechSet N M Z).card -
        ((causeDetMechSet N π.M₁ π.Z₁).card + (causeDetMechSet N π.M₂ π.Z₂).card) : ℕ) : ℝ) := by
    have hnat : ((Z.card - (causeDetMechSet N π.M₁ π.Z₁).card) -
        (causeDetMechSet N π.M₂ π.Z₂).card) - (Z.card - (causeDetMechSet N M Z).card) =
        (causeDetMechSet N M Z).card -
          ((causeDetMechSet N π.M₁ π.Z₁).card + (causeDetMechSet N π.M₂ π.Z₂).card) := by omega
    conv_rhs => rw [← hnat]
    exact (Nat.cast_sub (by omega)).symm
  rw [InformationTheory.intrinsicDiff_uniform_two_pow (causeSolSet_subset_partCauseSolSet π)
    ⟨fun _ ↦ true, allOnes_mem_causeSolSet N M Z⟩ (card_causeSolSet hN h3 M Z)
    (card_partCauseSolSet hN h3 π) (funext (mechCauseRep_circNet_allOnes hN h3 M Z))
    (funext (mechPartCauseRep_circNet_allOnes hN h3 π)), hcast]

/-- The all-`true` purview state attains the cause intrinsic difference on `circNet N` whenever
`MechBipartition M Z` is nonempty. -/
theorem isMaxPurviewState_cause_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (M Z : Finset (ZMod N)) (hne : Nonempty (InformationTheory.MechBipartition M Z)) :
    InformationTheory.IsMaxPurviewState M Z (fun _ ↦ true)
      (InformationTheory.mechCauseRep (circNet N) M (fun _ ↦ true) Z)
      (InformationTheory.mechPartCauseRep (circNet N) M (fun _ ↦ true) Z)
      (InformationTheory.mechPhiCausePurview (circNet N) M (fun _ ↦ true) Z) :=
  isMaxPurviewState_uniform_two_pow M Z hne _ _ _
    (by rw [InformationTheory.mechPhiCausePurview_def, dite_eq_left hne])
    (causeSolSet N M Z) (Z.card - (causeDetMechSet N M Z).card)
    (allOnes_mem_causeSolSet N M Z) (card_causeSolSet hN h3 M Z)
    (funext (mechCauseRep_circNet_allOnes hN h3 M Z))
    (fun π ↦ partCauseSolSet π)
    (fun π ↦ (Z.card - (causeDetMechSet N π.M₁ π.Z₁).card) -
      (causeDetMechSet N π.M₂ π.Z₂).card)
    (fun π ↦ causeSolSet_subset_partCauseSolSet π)
    (fun π ↦ card_partCauseSolSet hN h3 π)
    (fun π ↦ funext (mechPartCauseRep_circNet_allOnes hN h3 π))

/-- Positive `mechPhiCausePurview` at the all-ones state forces `M.biUnion (circWindow N) ⊆ Z`
(in particular `M ⊆ Z`). -/
theorem biUnion_circWindow_subset_of_pos_mechPhiCausePurview {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (h3 : ¬ (3 ∣ N)) (M Z : Finset (ZMod N))
    (hpos : 0 < InformationTheory.mechPhiCausePurview (circNet N) M (fun _ ↦ true) Z) :
    M.biUnion (circWindow N) ⊆ Z := by
  intro w₀ hw₀; by_contra hwZ
  obtain ⟨i₀, hi₀M, hwi₀⟩ := Finset.mem_biUnion.1 hw₀
  have hi₀_not : i₀ ∉ causeDetMechSet N M Z := fun hi₀D ↦
    hwZ ((mem_causeDetMechSet_iff N M Z i₀).1 hi₀D |>.2 hwi₀)
  obtain ⟨π₀⟩ := nonempty_mechBipartition_of_pos_mechPhiCausePurview
    (circNet N) M (fun _ ↦ true) Z hpos
  by_cases hM_rest : (M \ {i₀}).Nonempty
  · let π : InformationTheory.MechBipartition M Z :=
      { M₁ := {i₀}, M₂ := M \ {i₀}, Z₁ := ∅, Z₂ := Z,
        disjoint_M := Finset.disjoint_left.2 fun x hx1 hx2 ↦ (Finset.mem_sdiff.1 hx2).2 hx1,
        union_M := Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hi₀M),
        disjoint_Z := Finset.disjoint_empty_left Z, union_Z := Finset.empty_union Z,
        nonempty_left := Or.inl (Finset.singleton_nonempty i₀), nonempty_right := Or.inl hM_rest }
    have hle := InformationTheory.mechPhiCausePurview_le (circNet N) M (fun _ ↦ true) Z π
    rw [intrinsicDiff_mechCauseRep_circNet_allOnes hN h3] at hle
    have h1_empty : causeDetMechSet N ({i₀} : Finset (ZMod N)) ∅ = ∅ := by
      ext x; simp [causeDetMechSet_def, circWindow_def]
    have h2_eq : causeDetMechSet N (M \ {i₀}) Z = causeDetMechSet N M Z := by
      ext x
      simp only [mem_causeDetMechSet_iff, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hxM, _⟩, hxW⟩ ↦ ⟨hxM, hxW⟩, fun ⟨hxM, hxW⟩ ↦ ⟨⟨hxM, ?_⟩, hxW⟩⟩
      intro h; rw [h] at hxM hxW; exact hi₀_not ((mem_causeDetMechSet_iff N M Z i₀).2 ⟨hxM, hxW⟩)
    rw [h1_empty, h2_eq, Finset.card_empty, zero_add, Nat.sub_self, Nat.cast_zero,
      mul_zero] at hle
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hM_rest
    have hM_eq : M = {i₀} := by
      have hu := Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hi₀M)
      rw [hM_rest, Finset.union_empty] at hu; exact hu.symm
    have hD_empty : causeDetMechSet N M Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxM, hxW⟩ := (mem_causeDetMechSet_iff N M Z x).1 hx
      have hxi : x = i₀ := Finset.mem_singleton.1 (hM_eq ▸ hxM)
      exact hi₀_not ((mem_causeDetMechSet_iff N M Z i₀).2 ⟨hi₀M, hxi ▸ hxW⟩)
    have hle := InformationTheory.mechPhiCausePurview_le (circNet N) M (fun _ ↦ true) Z π₀
    rw [intrinsicDiff_mechCauseRep_circNet_allOnes hN h3, hD_empty, Finset.card_empty,
      Nat.zero_sub, Nat.cast_zero, mul_zero] at hle
    linarith

/-- For an arc `M = arcAt N a L` with `3 ≤ N`, `¬ (3 ∣ N)`, and `3 ≤ L`, taking
`Z = M.biUnion (circWindow N)` yields `(1 / 2) ^ N ≤ mechPhiCausePurview` at the all-ones state.
-/
theorem one_div_two_pow_le_mechPhiCausePurview_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (h3 : ¬ (3 ∣ N)) (a : ZMod N) {L : ℕ} (hL : 3 ≤ L) :
    (1 / 2 : ℝ) ^ N ≤
      InformationTheory.mechPhiCausePurview (circNet N) (arcAt N a L) (fun _ ↦ true)
        ((arcAt N a L).biUnion (circWindow N)) := by
  let M := arcAt N a L
  let Zc := M.biUnion (circWindow N)
  have hM_card : 3 ≤ M.card := by
    dsimp only [M]
    by_cases hLN : L ≤ N
    · rw [card_arcAt_of_le a hLN]; exact hL
    · rw [arcAt_eq_univ_of_ge a (by omega : N ≤ L), Finset.card_univ, ZMod.card]; exact hN
  have hne : Nonempty (InformationTheory.MechBipartition M Zc) :=
    nonempty_mechBipartition_of_two_le_card (by omega) Zc
  have hD_eq : causeDetMechSet N M Zc = M := by
    ext i; simp only [mem_causeDetMechSet_iff, and_iff_left_iff_imp]
    exact fun hi w hw ↦ Finset.mem_biUnion.2 ⟨i, hi, hw⟩
  rw [InformationTheory.mechPhiCausePurview_def, dite_eq_left hne]
  refine Finset.le_inf' _ _ fun π _ ↦ ?_
  rw [intrinsicDiff_mechCauseRep_circNet_allOnes hN h3, hD_eq]
  have hcard_pos : 1 ≤ M.card -
      ((causeDetMechSet N π.M₁ π.Z₁).card + (causeDetMechSet N π.M₂ π.Z₂).card) := by
    by_contra h0
    have hsub_I : causeDetMechSet N π.M₁ π.Z₁ ∪ causeDetMechSet N π.M₂ π.Z₂ ⊆ M := fun i hi ↦ by
      rcases Finset.mem_union.1 hi with h1 | h2
      · exact π.subset_M_left (causeDetMechSet_subset_M N π.M₁ π.Z₁ h1)
      · exact π.subset_M_right (causeDetMechSet_subset_M N π.M₂ π.Z₂ h2)
    have hdisj_I : Disjoint (causeDetMechSet N π.M₁ π.Z₁) (causeDetMechSet N π.M₂ π.Z₂) :=
      Finset.disjoint_left.2 fun i h1 h2 ↦
        Finset.disjoint_left.1 π.disjoint_M (causeDetMechSet_subset_M N π.M₁ π.Z₁ h1)
          (causeDetMechSet_subset_M N π.M₂ π.Z₂ h2)
    have hunion_I : causeDetMechSet N π.M₁ π.Z₁ ∪ causeDetMechSet N π.M₂ π.Z₂ = M := by
      refine Finset.eq_of_subset_of_card_le hsub_I ?_
      rw [Finset.card_union_of_disjoint hdisj_I]; omega
    have hM_step : ∀ i ∈ M,
        (i ∈ π.M₁ → circWindow N i ⊆ π.Z₁) ∧ (i ∈ π.M₂ → circWindow N i ⊆ π.Z₂) := by
      intro i hi
      have hiU : i ∈ causeDetMechSet N π.M₁ π.Z₁ ∪ causeDetMechSet N π.M₂ π.Z₂ := hunion_I ▸ hi
      refine ⟨fun hi1 ↦ ?_, fun hi2 ↦ ?_⟩
      · rcases Finset.mem_union.1 hiU with h1 | h2
        · exact (mem_causeDetMechSet_iff N π.M₁ π.Z₁ i).1 h1 |>.2
        · exact False.elim (Finset.disjoint_left.1 π.disjoint_M hi1
            (causeDetMechSet_subset_M N π.M₂ π.Z₂ h2))
      · rcases Finset.mem_union.1 hiU with h1 | h2
        · exact False.elim (Finset.disjoint_left.1 π.disjoint_M
            (causeDetMechSet_subset_M N π.M₁ π.Z₁ h1) hi2)
        · exact (mem_causeDetMechSet_iff N π.M₂ π.Z₂ i).1 h2 |>.2
    have hM_arc : ∃ K' : ℕ, 1 ≤ K' ∧ M = arcAt N a K' := by
      by_cases hLN : L ≤ N
      · exact ⟨L, by omega, rfl⟩
      · exact ⟨N, by omega, (arcAt_eq_univ_of_ge a (by omega : N ≤ L)).trans
          (arcAt_eq_univ_of_ge a (le_refl N)).symm⟩
    obtain ⟨K', hK', hM_eq⟩ := hM_arc
    have hM_side : M ⊆ π.M₁ ∨ M ⊆ π.M₂ := by
      rw [hM_eq]
      refine arcAt_subset_left_or_right a hK' (hM_eq ▸ π.union_M) fun i hi hi1 ↦ ?_
      rw [← hM_eq] at hi hi1
      have hi1_U : i + 1 ∈ π.M₁ ∪ π.M₂ := by rw [π.union_M]; exact hi1
      refine ⟨fun hi_in1 ↦ ?_, fun hi_in2 ↦ ?_⟩
      · have hw1 : i + 1 ∈ π.Z₁ := (hM_step i hi).1 hi_in1 (by simp)
        rcases Finset.mem_union.1 hi1_U with h1 | h2
        · exact h1
        · exact False.elim (Finset.disjoint_left.1 π.disjoint_Z hw1
            ((hM_step (i + 1) hi1).2 h2 (by simp)))
      · have hw2 : i + 1 ∈ π.Z₂ := (hM_step i hi).2 hi_in2 (by simp)
        rcases Finset.mem_union.1 hi1_U with h1 | h2
        · exact False.elim (Finset.disjoint_left.1 π.disjoint_Z
            ((hM_step (i + 1) hi1).1 h1 (by simp)) hw2)
        · exact h2
    rcases hM_side with hM1 | hM2
    · have hZ_sub1 : Zc ⊆ π.Z₁ := fun z hz ↦ by
        obtain ⟨i, hiM, hzi⟩ := Finset.mem_biUnion.1 hz
        exact (hM_step i hiM).1 (hM1 hiM) hzi
      rcases π.nonempty_right with ⟨w, hw⟩ | ⟨z, hz⟩
      · exact Finset.disjoint_left.1 π.disjoint_M (hM1 (π.subset_M_right hw)) hw
      · exact Finset.disjoint_left.1 π.disjoint_Z (hZ_sub1 (π.subset_Z_right hz)) hz
    · have hZ_sub2 : Zc ⊆ π.Z₂ := fun z hz ↦ by
        obtain ⟨i, hiM, hzi⟩ := Finset.mem_biUnion.1 hz
        exact (hM_step i hiM).2 (hM2 hiM) hzi
      rcases π.nonempty_left with ⟨w, hw⟩ | ⟨z, hz⟩
      · exact Finset.disjoint_left.1 π.disjoint_M hw (hM2 (π.subset_M_left hw))
      · exact Finset.disjoint_left.1 π.disjoint_Z hz (hZ_sub2 (π.subset_Z_left hz))
  have hpow_le : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (Zc.card - M.card) := by
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hZc_le : Zc.card ≤ N :=
      (Finset.card_le_card (Finset.subset_univ Zc)).trans (by rw [Finset.card_univ, ZMod.card])
    omega
  have hreal_one : (1 : ℝ) ≤
      (((M.card - ((causeDetMechSet N π.M₁ π.Z₁).card + (causeDetMechSet N π.M₂ π.Z₂).card) : ℕ)) :
        ℝ) := by exact_mod_cast hcard_pos
  calc (1 / 2 : ℝ) ^ N
      ≤ (1 / 2 : ℝ) ^ (Zc.card - M.card) * 1 := by simpa using hpow_le
    _ ≤ (1 / 2 : ℝ) ^ (Zc.card - M.card) *
          (((M.card - ((causeDetMechSet N π.M₁ π.Z₁).card +
            (causeDetMechSet N π.M₂ π.Z₂).card) : ℕ)) : ℝ) :=
        mul_le_mul_of_nonneg_left hreal_one (pow_nonneg (by norm_num) _)

/-! ### 4. Contiguous Arcs as Distinction Mechanisms (`prop:arcsare`) -/

section SubstrateTransport

private def finsetUnivEquiv {α : Type*} [Fintype α] : (Finset.univ : Finset α) ≃ α where
  toFun i := i.1
  invFun a := ⟨a, Finset.mem_univ a⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subEquiv {α β : Type*} (e : α ≃ β) (A : Finset α) :
    A ≃ A.map e.toEmbedding where
  toFun i := ⟨e i.1, Finset.mem_map_of_mem _ i.2⟩
  invFun j := ⟨e.symm j.1, by
    rcases Finset.mem_map.1 j.2 with ⟨a, ha, hae⟩
    rwa [show e.symm j.1 = a from (congrArg e.symm hae.symm).trans (e.symm_apply_apply a)]⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.1)
  right_inv j := Subtype.ext (e.apply_symm_apply j.1)

private def transportState {α β : Type*} (e : α ≃ β)
    (A : Finset α) (f : A → Bool) : A.map e.toEmbedding → Bool :=
  fun j ↦ f ((subEquiv e A).symm j)

private def bipEquiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (M Z : Finset α) :
    InformationTheory.MechBipartition M Z ≃
      InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding) where
  toFun π :=
    { M₁ := π.M₁.map e.toEmbedding, M₂ := π.M₂.map e.toEmbedding,
      Z₁ := π.Z₁.map e.toEmbedding, Z₂ := π.Z₂.map e.toEmbedding,
      disjoint_M := (Finset.disjoint_map _).2 π.disjoint_M,
      union_M := by rw [← Finset.map_union, π.union_M],
      disjoint_Z := (Finset.disjoint_map _).2 π.disjoint_Z,
      union_Z := by rw [← Finset.map_union, π.union_Z],
      nonempty_left := π.nonempty_left.imp (·.map) (·.map),
      nonempty_right := π.nonempty_right.imp (·.map) (·.map) }
  invFun π' :=
    { M₁ := π'.M₁.map e.symm.toEmbedding, M₂ := π'.M₂.map e.symm.toEmbedding,
      Z₁ := π'.Z₁.map e.symm.toEmbedding, Z₂ := π'.Z₂.map e.symm.toEmbedding,
      disjoint_M := (Finset.disjoint_map _).2 π'.disjoint_M,
      union_M := by rw [← Finset.map_union, π'.union_M]; ext; simp,
      disjoint_Z := (Finset.disjoint_map _).2 π'.disjoint_Z,
      union_Z := by rw [← Finset.map_union, π'.union_Z]; ext; simp,
      nonempty_left := π'.nonempty_left.imp (·.map) (·.map),
      nonempty_right := π'.nonempty_right.imp (·.map) (·.map) }
  left_inv _ := InformationTheory.MechBipartition.ext
    (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp)
  right_inv _ := InformationTheory.MechBipartition.ext
    (by ext; simp) (by ext; simp) (by ext; simp) (by ext; simp)

private lemma transport_intrinsicDiff {α β : Type*} (e : α ≃ β)
    (Z : Finset α) (p' q' : (Z.map e.toEmbedding → Bool) → ℝ) :
    InformationTheory.intrinsicDiff (fun yZ ↦ p' (transportState e Z yZ))
        (fun yZ ↦ q' (transportState e Z yZ)) =
      InformationTheory.intrinsicDiff p' q' := by
  classical
  let eqv := Equiv.piCongrLeft' (fun _ ↦ Bool) (subEquiv e Z)
  rw [InformationTheory.intrinsicDiff_eq_sup', InformationTheory.intrinsicDiff_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun yZ _ ↦ ?_) (Finset.sup'_le _ _ fun yZ' _ ↦ ?_)
  · exact Finset.le_sup' (fun w ↦ if p' w = 0 then 0 else p' w * Real.logb 2 (p' w / q' w))
      (Finset.mem_univ (transportState e Z yZ))
  · have hback : transportState e Z (eqv.symm yZ') = yZ' := by
      funext j; simp [eqv, transportState]
    have hle := Finset.le_sup'
      (fun w ↦ if p' (transportState e Z w) = 0 then 0
        else p' (transportState e Z w) *
          Real.logb 2 (p' (transportState e Z w) / q' (transportState e Z w)))
      (Finset.mem_univ (eqv.symm yZ'))
    rwa [hback] at hle

private lemma transport_inf_bip {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (M Z : Finset α)
    {d₁ : Decidable (Nonempty (InformationTheory.MechBipartition M Z))}
    {d₂ : Decidable (Nonempty
      (InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding)))}
    (fα : InformationTheory.MechBipartition M Z → ℝ)
    (fβ : InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding) → ℝ)
    (hf : ∀ π, fα π = fβ (bipEquiv e M Z π)) :
    (@dite _ (Nonempty (InformationTheory.MechBipartition M Z)) d₁
      (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty fα) (fun _ ↦ 0)) =
    (@dite _ (Nonempty
      (InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding))) d₂
      (fun _ ↦ Finset.univ.inf' Finset.univ_nonempty fβ) (fun _ ↦ 0)) := by
  by_cases h : Nonempty (InformationTheory.MechBipartition M Z)
  · have h' : Nonempty
        (InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding)) :=
      ⟨bipEquiv e M Z h.some⟩
    rw [dite_eq_left h, dite_eq_left h']
    refine le_antisymm (Finset.le_inf' _ _ fun π' _ ↦ ?_) (Finset.le_inf' _ _ fun π _ ↦ ?_)
    · have h1 := hf ((bipEquiv e M Z).symm π')
      rw [(bipEquiv e M Z).apply_symm_apply] at h1
      rw [← h1]; exact Finset.inf'_le _ (Finset.mem_univ _)
    · rw [hf π]; exact Finset.inf'_le _ (Finset.mem_univ _)
  · have h' : ¬ Nonempty
        (InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding)) :=
      fun ⟨π'⟩ ↦ h ⟨(bipEquiv e M Z).symm π'⟩
    rw [dite_eq_right h, dite_eq_right h']

private lemma transport_sup_purview {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (gα : Finset α → ℝ) (gβ : Finset β → ℝ) (hg : ∀ Z, gα Z = gβ (Z.map e.toEmbedding)) :
    Finset.univ.sup' Finset.univ_nonempty gα = Finset.univ.sup' Finset.univ_nonempty gβ := by
  refine le_antisymm (Finset.sup'_le _ _ fun Z _ ↦ ?_) (Finset.sup'_le _ _ fun Z' _ ↦ ?_)
  · rw [hg Z]; exact Finset.le_sup' _ (Finset.mem_univ _)
  · have hZ' : (Z'.map e.symm.toEmbedding).map e.toEmbedding = Z' := by ext b; simp
    have h1 := hg (Z'.map e.symm.toEmbedding)
    rw [hZ'] at h1; rw [← h1]; exact Finset.le_sup' _ (Finset.mem_univ _)

private lemma transport_sum_agreeSet {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Finset α) (m : A → Bool)
    (gα : (α → Bool) → ℝ) (gβ : (β → Bool) → ℝ)
    (hg : ∀ x : α → Bool, gα x = gβ (fun b ↦ x (e.symm b))) :
    ∑ x ∈ InformationTheory.agreeSet A m, gα x =
      ∑ y ∈ InformationTheory.agreeSet (A.map e.toEmbedding) (transportState e A m), gβ y :=
  Finset.sum_bij (fun x _ b ↦ x (e.symm b))
    (fun x hx ↦ (InformationTheory.mem_agreeSet_iff _ _ _).2 fun i' ↦
      (InformationTheory.mem_agreeSet_iff _ _ _).1 hx ((subEquiv e A).symm i'))
    (fun _ _ _ _ h ↦ by funext a; simpa using congrFun h (e a))
    (fun y hy ↦ ⟨fun a ↦ y (e a), (InformationTheory.mem_agreeSet_iff _ _ _).2 fun i ↦ by
      simpa [transportState, subEquiv] using
        (InformationTheory.mem_agreeSet_iff _ _ _).1 hy (subEquiv e A i), by funext b; simp⟩)
    (fun x _ ↦ hg x)

private lemma transport_mechEffectRep {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M Z : Finset α) (m : M → Bool) (yZ : Z → Bool) :
    InformationTheory.mechEffectRep subα M m Z yZ =
      InformationTheory.mechEffectRep subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) (transportState e Z yZ) := by
  rw [InformationTheory.mechEffectRep_def, InformationTheory.mechEffectRep_def]
  refine Fintype.prod_equiv (subEquiv e Z) _ _ fun j ↦ ?_
  have htpm_u : InformationTheory.mechUnitEffectTpm subα M m j.1 =
      InformationTheory.mechUnitEffectTpm subβ (M.map e.toEmbedding) (transportState e M m)
        (e j.1) := by
    rw [InformationTheory.mechUnitEffectTpm_def, InformationTheory.mechUnitEffectTpm_def,
      Fintype.card_congr e, Finset.card_map,
      transport_sum_agreeSet e M m (subα.tpm j.1) (subβ.tpm (e j.1)) (htpm j.1)]
  rw [htpm_u]; simp [transportState, subEquiv]

private lemma transport_mechPartEffectRep {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M Z : Finset α) (m : M → Bool) (π : InformationTheory.MechBipartition M Z) (yZ : Z → Bool) :
    InformationTheory.mechPartEffectRep subα M m Z π yZ =
      InformationTheory.mechPartEffectRep subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) (bipEquiv e M Z π) (transportState e Z yZ) := by
  rw [InformationTheory.mechPartEffectRep_def, InformationTheory.mechPartEffectRep_def,
    transport_mechEffectRep e htpm, transport_mechEffectRep e htpm]; rfl

private lemma transport_mechPhiEffectPurview {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M Z : Finset α) (m : M → Bool) :
    InformationTheory.mechPhiEffectPurview subα M m Z =
      InformationTheory.mechPhiEffectPurview subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) := by
  classical
  rw [InformationTheory.mechPhiEffectPurview_def, InformationTheory.mechPhiEffectPurview_def]
  refine transport_inf_bip e M Z _ _ fun π ↦ ?_
  rw [funext (transport_mechEffectRep e htpm M Z m),
    funext (transport_mechPartEffectRep e htpm M Z m π), transport_intrinsicDiff]

private lemma transport_mechCauseRep {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M Z : Finset α) (m : M → Bool) (xZ : Z → Bool) :
    InformationTheory.mechCauseRep subα M m Z xZ =
      InformationTheory.mechCauseRep subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) (transportState e Z xZ) := by
  have hraw : ∀ wZ : Z → Bool, InformationTheory.mechCauseRaw subα M m Z wZ =
      InformationTheory.mechCauseRaw subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) (transportState e Z wZ) := fun wZ ↦ by
    rw [InformationTheory.mechCauseRaw_def, InformationTheory.mechCauseRaw_def]
    refine Fintype.prod_equiv (subEquiv e M) _ _ fun i ↦ ?_
    have hlik : InformationTheory.mechUnitCauseLik subα i.1 (m i) Z wZ =
        InformationTheory.mechUnitCauseLik subβ (e i.1) (m i) (Z.map e.toEmbedding)
          (transportState e Z wZ) := by
      rw [InformationTheory.mechUnitCauseLik_def, InformationTheory.mechUnitCauseLik_def,
        Fintype.card_congr e, Finset.card_map,
        transport_sum_agreeSet e Z wZ
          (fun x ↦ InformationTheory.BinarySubstrate.unitProb subα i.1 x (m i))
          (fun y ↦ InformationTheory.BinarySubstrate.unitProb subβ (e i.1) y (m i))
          (fun x ↦ by simp only [InformationTheory.BinarySubstrate.unitProb_def, htpm i.1 x])]
    rw [hlik]; simp [transportState, subEquiv]
  rw [InformationTheory.mechCauseRep_def, InformationTheory.mechCauseRep_def, hraw]
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) (subEquiv e Z)) _ _ fun wZ ↦ ?_
  rw [hraw]; congr 1

private lemma transport_mechPartCauseRep {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M Z : Finset α) (m : M → Bool) (π : InformationTheory.MechBipartition M Z) (xZ : Z → Bool) :
    InformationTheory.mechPartCauseRep subα M m Z π xZ =
      InformationTheory.mechPartCauseRep subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) (bipEquiv e M Z π) (transportState e Z xZ) := by
  rw [InformationTheory.mechPartCauseRep_def, InformationTheory.mechPartCauseRep_def,
    transport_mechCauseRep e htpm, transport_mechCauseRep e htpm]; rfl

private lemma transport_mechPhiCausePurview {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M Z : Finset α) (m : M → Bool) :
    InformationTheory.mechPhiCausePurview subα M m Z =
      InformationTheory.mechPhiCausePurview subβ (M.map e.toEmbedding) (transportState e M m)
        (Z.map e.toEmbedding) := by
  classical
  rw [InformationTheory.mechPhiCausePurview_def, InformationTheory.mechPhiCausePurview_def]
  refine transport_inf_bip e M Z _ _ fun π ↦ ?_
  rw [funext (transport_mechCauseRep e htpm M Z m),
    funext (transport_mechPartCauseRep e htpm M Z m π), transport_intrinsicDiff]

private lemma transport_mechPhiE {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M : Finset α) (m : M → Bool) :
    InformationTheory.mechPhiE subα M m =
      InformationTheory.mechPhiE subβ (M.map e.toEmbedding) (transportState e M m) := by
  rw [InformationTheory.mechPhiE_def, InformationTheory.mechPhiE_def]
  exact transport_sup_purview e _ _ (transport_mechPhiEffectPurview e htpm M · m)

private lemma transport_mechPhiC {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M : Finset α) (m : M → Bool) :
    InformationTheory.mechPhiC subα M m =
      InformationTheory.mechPhiC subβ (M.map e.toEmbedding) (transportState e M m) := by
  rw [InformationTheory.mechPhiC_def, InformationTheory.mechPhiC_def]
  exact transport_sup_purview e _ _ (transport_mechPhiCausePurview e htpm M · m)

private lemma transport_mechPhiD {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (M : Finset α) (m : M → Bool) :
    InformationTheory.mechPhiD subα M m =
      InformationTheory.mechPhiD subβ (M.map e.toEmbedding) (transportState e M m) := by
  rw [InformationTheory.mechPhiD_def, InformationTheory.mechPhiD_def,
    transport_mechPhiE e htpm, transport_mechPhiC e htpm]

private lemma transport_isMaxPurviewState {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M Z : Finset α) (z : Z → Bool)
    (p' : (Z.map e.toEmbedding → Bool) → ℝ)
    (q' : InformationTheory.MechBipartition (M.map e.toEmbedding) (Z.map e.toEmbedding) →
      (Z.map e.toEmbedding → Bool) → ℝ)
    (phiZ : ℝ) :
    InformationTheory.IsMaxPurviewState M Z z
        (fun yZ ↦ p' (transportState e Z yZ))
        (fun π yZ ↦ q' (bipEquiv e M Z π) (transportState e Z yZ)) phiZ ↔
      InformationTheory.IsMaxPurviewState (M.map e.toEmbedding) (Z.map e.toEmbedding)
        (transportState e Z z) p' q' phiZ := by
  rw [InformationTheory.isMaxPurviewState_def, InformationTheory.isMaxPurviewState_def]
  constructor
  · rintro ⟨π, h1, h2⟩
    refine ⟨bipEquiv e M Z π, ?_, ?_⟩ <;> rwa [← transport_intrinsicDiff e Z]
  · rintro ⟨π', h1, h2⟩
    refine ⟨(bipEquiv e M Z).symm π', ?_, ?_⟩ <;>
    · have hq : ∀ yZ, q' ((bipEquiv e M Z) ((bipEquiv e M Z).symm π'))
          (transportState e Z yZ) = q' π' (transportState e Z yZ) := fun yZ ↦ by
        rw [(bipEquiv e M Z).apply_symm_apply]
      simp_rw [hq]; rwa [transport_intrinsicDiff]

private lemma transport_isConsistentStatedUnits {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (Z₁ Z₂ : Finset α) (z₁ : Z₁ → Bool) (z₂ : Z₂ → Bool) :
    InformationTheory.IsConsistentStatedUnits
        (InformationTheory.statedUnits Z₁ z₁) (InformationTheory.statedUnits Z₂ z₂) ↔
      InformationTheory.IsConsistentStatedUnits
        (InformationTheory.statedUnits (Z₁.map e.toEmbedding) (transportState e Z₁ z₁))
        (InformationTheory.statedUnits (Z₂.map e.toEmbedding) (transportState e Z₂ z₂)) := by
  simp only [InformationTheory.isConsistentStatedUnits_def, InformationTheory.mem_statedUnits_iff]
  constructor
  · intro h b c₁ c₂ ⟨hb1, hc1⟩ ⟨hb2, hc2⟩
    rcases Finset.mem_map.1 hb1 with ⟨a, ha1, rfl⟩
    have ha2 : a ∈ Z₂ := by
      rcases Finset.mem_map.1 hb2 with ⟨a', ha', hae⟩; rwa [← e.injective hae]
    exact h a c₁ c₂ ⟨ha1, by simpa [transportState, subEquiv] using hc1⟩
      ⟨ha2, by simpa [transportState, subEquiv] using hc2⟩
  · intro h a c₁ c₂ ⟨ha1, hc1⟩ ⟨ha2, hc2⟩
    exact h (e a) c₁ c₂ ⟨Finset.mem_map_of_mem _ ha1, by simpa [transportState, subEquiv] using hc1⟩
      ⟨Finset.mem_map_of_mem _ ha2, by simpa [transportState, subEquiv] using hc2⟩

private lemma transport_isCongruentMaxPair {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {subα : InformationTheory.BinarySubstrate α} {subβ : InformationTheory.BinarySubstrate β}
    (htpm : ∀ (j : α) (x : α → Bool), subα.tpm j x = subβ.tpm (e j) (fun b ↦ x (e.symm b)))
    (sα : α → Bool) (M Zc : Finset α) (zc : Zc → Bool) (Ze : Finset α) (ze : Ze → Bool) :
    InformationTheory.IsCongruentMaxPair subα sα M Zc zc Ze ze ↔
      InformationTheory.IsCongruentMaxPair subβ (fun b ↦ sα (e.symm b))
        (M.map e.toEmbedding) (Zc.map e.toEmbedding) (transportState e Zc zc)
        (Ze.map e.toEmbedding) (transportState e Ze ze) := by
  have hm : transportState e M (fun i : M ↦ sα i.1) =
      fun i : M.map e.toEmbedding ↦ sα (e.symm i.1) := rfl
  simp only [InformationTheory.isCongruentMaxPair_def]
  rw [← hm, transport_mechPhiCausePurview e htpm, transport_mechPhiC e htpm,
    transport_mechPhiEffectPurview e htpm, transport_mechPhiE e htpm,
    show InformationTheory.mechCauseRep subα M _ Zc = fun xZ ↦
        InformationTheory.mechCauseRep subβ (M.map e.toEmbedding)
          (transportState e M fun i : M ↦ sα i.1) (Zc.map e.toEmbedding)
          (transportState e Zc xZ) from funext (transport_mechCauseRep e htpm M Zc _),
    show InformationTheory.mechPartCauseRep subα M _ Zc = fun π xZ ↦
        InformationTheory.mechPartCauseRep subβ (M.map e.toEmbedding)
          (transportState e M fun i : M ↦ sα i.1) (Zc.map e.toEmbedding)
          (bipEquiv e M Zc π) (transportState e Zc xZ) from
      funext fun π ↦ funext (transport_mechPartCauseRep e htpm M Zc _ π),
    show InformationTheory.mechEffectRep subα M _ Ze = fun yZ ↦
        InformationTheory.mechEffectRep subβ (M.map e.toEmbedding)
          (transportState e M fun i : M ↦ sα i.1) (Ze.map e.toEmbedding)
          (transportState e Ze yZ) from funext (transport_mechEffectRep e htpm M Ze _),
    show InformationTheory.mechPartEffectRep subα M _ Ze = fun π yZ ↦
        InformationTheory.mechPartEffectRep subβ (M.map e.toEmbedding)
          (transportState e M fun i : M ↦ sα i.1) (Ze.map e.toEmbedding)
          (bipEquiv e M Ze π) (transportState e Ze yZ) from
      funext fun π ↦ funext (transport_mechPartEffectRep e htpm M Ze _ π),
    transport_isMaxPurviewState e M Zc zc _ _ _, transport_isMaxPurviewState e M Ze ze _ _ _,
    transport_isConsistentStatedUnits e Zc Ze zc ze,
    transport_isConsistentStatedUnits e Zc M zc _, transport_isConsistentStatedUnits e Ze M ze _]

private lemma condSubstrate_univ_htpm (N : ℕ) [NeZero N] (u : State N)
    (j : ↥(Finset.univ : Finset (ZMod N))) (x : ↥(Finset.univ : Finset (ZMod N)) → Bool) :
    ((circNet N).condSubstrate Finset.univ u).tpm j x =
      (circNet N).tpm (finsetUnivEquiv j) (fun z ↦ x (finsetUnivEquiv.symm z)) := by
  rw [InformationTheory.BinarySubstrate.tpm_condSubstrate]
  congr 1; ext z; simp [finsetUnivEquiv]

private lemma mechPhiCausePurview_arc_eq_mechPhiC {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (a : ZMod N) {L : ℕ} (hL : 3 ≤ L) :
    InformationTheory.mechPhiCausePurview (circNet N) (arcAt N a L) (fun _ ↦ true)
        ((arcAt N a L).biUnion (circWindow N)) =
      InformationTheory.mechPhiC (circNet N) (arcAt N a L) (fun _ ↦ true) := by
  let M := arcAt N a L; let Zc₀ := M.biUnion (circWindow N)
  have hM_card : 3 ≤ M.card := by
    dsimp only [M]; by_cases hLN : L ≤ N
    · rw [card_arcAt_of_le a hLN]; exact hL
    · rw [arcAt_eq_univ_of_ge a (by omega : N ≤ L), Finset.card_univ, ZMod.card]; exact hN
  have hne_c : Nonempty (InformationTheory.MechBipartition M Zc₀) :=
    nonempty_mechBipartition_of_two_le_card (by omega) Zc₀
  refine le_antisymm (InformationTheory.mechPhiCausePurview_le_mechPhiC _ _ _ _) ?_
  rw [InformationTheory.mechPhiC_def, Finset.sup'_le_iff]; intro Z _
  by_cases hZ_pos : 0 < InformationTheory.mechPhiCausePurview (circNet N) M (fun _ ↦ true) Z
  · have hZc_sub : Zc₀ ⊆ Z :=
      biUnion_circWindow_subset_of_pos_mechPhiCausePurview hN h3 M Z hZ_pos
    conv_rhs => rw [InformationTheory.mechPhiCausePurview_def, dite_eq_left hne_c]
    refine Finset.le_inf' _ _ fun π₀ _ ↦ ?_
    let π : InformationTheory.MechBipartition M Z :=
      { M₁ := π₀.M₁, M₂ := π₀.M₂, Z₁ := π₀.Z₁, Z₂ := π₀.Z₂ ∪ (Z \ Zc₀),
        disjoint_M := π₀.disjoint_M, union_M := π₀.union_M,
        disjoint_Z := Finset.disjoint_union_right.2 ⟨π₀.disjoint_Z,
          Finset.disjoint_left.2 fun z hz1 hz2 ↦
            (Finset.mem_sdiff.1 hz2).2 (π₀.subset_Z_left hz1)⟩,
        union_Z := by rw [← Finset.union_assoc, π₀.union_Z, Finset.union_sdiff_of_subset hZc_sub],
        nonempty_left := π₀.nonempty_left,
        nonempty_right := π₀.nonempty_right.imp id fun h ↦ h.mono Finset.subset_union_left }
    refine (InformationTheory.mechPhiCausePurview_le (circNet N) M (fun _ ↦ true) Z π).trans ?_
    rw [intrinsicDiff_mechCauseRep_circNet_allOnes hN h3,
      intrinsicDiff_mechCauseRep_circNet_allOnes hN h3]
    have hIM_Z : causeDetMechSet N M Z = M := by
      ext i; simp only [mem_causeDetMechSet_iff, and_iff_left_iff_imp]
      exact fun hi ↦ (Finset.subset_biUnion_of_mem (circWindow N) hi).trans hZc_sub
    have hIM_Zc : causeDetMechSet N M Zc₀ = M := by
      ext i; simp only [mem_causeDetMechSet_iff, and_iff_left_iff_imp]
      exact fun hi ↦ Finset.subset_biUnion_of_mem (circWindow N) hi
    have hI2 : causeDetMechSet N π.M₂ π.Z₂ = causeDetMechSet N π₀.M₂ π₀.Z₂ := by
      ext i; simp only [π, mem_causeDetMechSet_iff, and_congr_right_iff]; intro hiM
      refine ⟨fun hsub w hw ↦ ?_, fun hsub ↦ hsub.trans Finset.subset_union_left⟩
      rcases Finset.mem_union.1 (hsub hw) with h1 | h2
      · exact h1
      · exact False.elim ((Finset.mem_sdiff.1 h2).2
          (Finset.mem_biUnion.2 ⟨i, π₀.subset_M_right hiM, hw⟩))
    rw [hIM_Z, hIM_Zc, hI2]
    refine mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_) (Nat.cast_nonneg _)
    have hcard := Finset.card_le_card hZc_sub; dsimp only [Zc₀, M] at hcard; omega
  · push Not at hZ_pos
    exact hZ_pos.trans ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N).trans
      (one_div_two_pow_le_mechPhiCausePurview_arc hN h3 a hL))

private lemma mem_partEffectDetSet_iff' {N : ℕ} [NeZero N] {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) (z : ZMod N) :
    z ∈ partEffectDetSet π ↔
      (z ∈ π.Z₁ ∧ z ∈ interiorUnits N π.M₁) ∨ (z ∈ π.Z₂ ∧ z ∈ interiorUnits N π.M₂) := by
  rw [partEffectDetSet_def, Finset.mem_union, Finset.mem_inter, Finset.mem_inter]

private lemma card_sdiff_partEffectDetSet_le_one_left {N : ℕ} [NeZero N]
    {M Z : Finset (ZMod N)} (π : InformationTheory.MechBipartition M Z) (zStar : ZMod N)
    (hM1 : π.M₁ = M) (hZ1 : π.Z₁ = Z \ {zStar}) :
    ((Z ∩ interiorUnits N M) \ partEffectDetSet π).card ≤ 1 := by
  refine (Finset.card_le_card (t := {zStar}) fun z hz ↦ ?_).trans
    (Finset.card_singleton zStar).le
  obtain ⟨hzZe, hnot⟩ := Finset.mem_sdiff.1 hz; obtain ⟨hzZ, hzZe'⟩ := Finset.mem_inter.1 hzZe
  rw [Finset.mem_singleton]; by_contra hne_z; apply hnot; rw [mem_partEffectDetSet_iff', hZ1, hM1]
  left; exact ⟨Finset.mem_sdiff.2 ⟨hzZ, Finset.mem_singleton.not.2 hne_z⟩, hzZe'⟩

private lemma card_sdiff_partEffectDetSet_le_one_right {N : ℕ} [NeZero N]
    {M Z : Finset (ZMod N)} (π : InformationTheory.MechBipartition M Z) (zStar : ZMod N)
    (hM2 : π.M₂ = M) (hZ2 : π.Z₂ = Z \ {zStar}) :
    ((Z ∩ interiorUnits N M) \ partEffectDetSet π).card ≤ 1 := by
  refine (Finset.card_le_card (t := {zStar}) fun z hz ↦ ?_).trans
    (Finset.card_singleton zStar).le
  obtain ⟨hzZe, hnot⟩ := Finset.mem_sdiff.1 hz; obtain ⟨hzZ, hzZe'⟩ := Finset.mem_inter.1 hzZe
  rw [Finset.mem_singleton]; by_contra hne_z; apply hnot; rw [mem_partEffectDetSet_iff', hZ2, hM2]
  right; exact ⟨Finset.mem_sdiff.2 ⟨hzZ, Finset.mem_singleton.not.2 hne_z⟩, hzZe'⟩

private lemma mechPhiEffectPurview_arc_eq_mechPhiE {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : ZMod N)
    {L : ℕ} (hL : 3 ≤ L) :
    InformationTheory.mechPhiEffectPurview (circNet N) (arcAt N a L) (fun _ ↦ true)
        (interiorUnits N (arcAt N a L)) =
      InformationTheory.mechPhiE (circNet N) (arcAt N a L) (fun _ ↦ true) := by
  let M := arcAt N a L; let Ze₀ := interiorUnits N M
  have hM_card : 3 ≤ M.card := by
    dsimp only [M]; by_cases hLN : L ≤ N
    · rw [card_arcAt_of_le a hLN]; exact hL
    · rw [arcAt_eq_univ_of_ge a (by omega : N ≤ L), Finset.card_univ, ZMod.card]; exact hN
  have hM_ne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hne_e : Nonempty (InformationTheory.MechBipartition M Ze₀) :=
    nonempty_mechBipartition_of_two_le_card (by omega) Ze₀
  refine le_antisymm (InformationTheory.mechPhiEffectPurview_le_mechPhiE _ _ _ _) ?_
  rw [InformationTheory.mechPhiE_def, Finset.sup'_le_iff]; intro Z _
  by_cases hZ_pos : 0 < InformationTheory.mechPhiEffectPurview (circNet N) M (fun _ ↦ true) Z
  · obtain ⟨πZ⟩ := nonempty_mechBipartition_of_pos_mechPhiEffectPurview
      (circNet N) M (fun _ ↦ true) Z hZ_pos
    have hZZe_ne : (Z ∩ Ze₀).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle := InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z πZ
      rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN] at hle
      have hzero : ((Z ∩ Ze₀) \ partEffectDetSet πZ).card = 0 := by simp [hemp]
      rw [hzero, Nat.cast_zero, mul_zero] at hle; linarith
    obtain ⟨zStar, hzStar⟩ := hZZe_ne
    conv_rhs => rw [InformationTheory.mechPhiEffectPurview_def, dite_eq_left hne_e]
    refine Finset.le_inf' _ _ fun π₀ _ ↦ ?_
    have hint_empty : interiorUnits N (∅ : Finset (ZMod N)) = ∅ := by
      ext z; simp [mem_interiorUnits_iff, circWindow_def]
    have hpow1 : (1 / 2 : ℝ) ^ (Z \ Ze₀).card ≤ (1 / 2 : ℝ) ^ (Ze₀ \ Ze₀).card := by
      rw [Finset.sdiff_self, Finset.card_empty, pow_zero]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hM1_ne : π₀.M₁.Nonempty
    · by_cases hM2_ne : π₀.M₂.Nonempty
      · let π : InformationTheory.MechBipartition M Z :=
          { M₁ := π₀.M₁, M₂ := π₀.M₂, Z₁ := Z ∩ π₀.Z₁, Z₂ := Z ∩ π₀.Z₂,
            disjoint_M := π₀.disjoint_M, union_M := π₀.union_M,
            disjoint_Z := Finset.disjoint_left.2 fun z hz1 hz2 ↦
              Finset.disjoint_left.1 π₀.disjoint_Z (Finset.mem_inter.1 hz1).2
                (Finset.mem_inter.1 hz2).2,
            union_Z := by
              ext z; simp only [Finset.mem_union, Finset.mem_inter]
              refine ⟨fun h ↦ h.elim And.left And.left, fun hzZ ↦ ?_⟩
              by_cases hzZe : z ∈ Ze₀
              · rcases Finset.mem_union.1 (by rwa [π₀.union_Z] : z ∈ π₀.Z₁ ∪ π₀.Z₂) with h1 | h2
                · exact Or.inl ⟨hzZ, h1⟩
                · exact Or.inr ⟨hzZ, h2⟩
              · exfalso
                let π' : InformationTheory.MechBipartition M Z :=
                  { M₁ := M, M₂ := ∅, Z₁ := Z \ {z}, Z₂ := {z},
                    disjoint_M := Finset.disjoint_empty_right M, union_M := Finset.union_empty M,
                    disjoint_Z := Finset.disjoint_sdiff.symm,
                    union_Z := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.2 hzZ),
                    nonempty_left := Or.inl hM_ne,
                    nonempty_right := Or.inr (Finset.singleton_nonempty z) }
                have hle' := InformationTheory.mechPhiEffectPurview_le
                  (circNet N) M (fun _ ↦ true) Z π'
                rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN] at hle'
                have hemp' : (Z ∩ Ze₀) \ partEffectDetSet π' = ∅ :=
                  Finset.sdiff_eq_empty_iff_subset.2 fun w hw ↦ by
                    obtain ⟨hwZ, hwZe⟩ := Finset.mem_inter.1 hw
                    rw [mem_partEffectDetSet_iff']; left
                    refine ⟨Finset.mem_sdiff.2 ⟨hwZ, ?_⟩, hwZe⟩
                    rw [Finset.mem_singleton]; rintro rfl; exact hzZe hwZe
                change (1 / 2 : ℝ) ^ (Z \ Ze₀).card *
                  (((Z ∩ Ze₀) \ partEffectDetSet π').card : ℝ) ≥ _ at hle'
                rw [hemp', Finset.card_empty, Nat.cast_zero, mul_zero] at hle'; linarith
            nonempty_left := Or.inl hM1_ne, nonempty_right := Or.inl hM2_ne }
        refine (InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z π).trans ?_
        rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN,
          intrinsicDiff_mechEffectRep_circNet_allOnes hN, Finset.inter_self]
        have hsub_diff : (Z ∩ Ze₀) \ partEffectDetSet π ⊆ Ze₀ \ partEffectDetSet π₀ := by
          intro z hz; obtain ⟨hzZe, hnot⟩ := Finset.mem_sdiff.1 hz
          obtain ⟨hzZ, hzZe'⟩ := Finset.mem_inter.1 hzZe
          refine Finset.mem_sdiff.2 ⟨hzZe', fun h0 ↦ hnot ?_⟩
          rw [mem_partEffectDetSet_iff'] at h0 ⊢
          rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Finset.mem_inter.2 ⟨hzZ, h1⟩, h2⟩
          · exact Or.inr ⟨Finset.mem_inter.2 ⟨hzZ, h1⟩, h2⟩
        dsimp only [Ze₀] at hsub_diff
        exact mul_le_mul hpow1 (Nat.cast_le.2 (Finset.card_le_card hsub_diff))
          (Nat.cast_nonneg _) (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty] at hM2_ne
        let π : InformationTheory.MechBipartition M Z :=
          { M₁ := M, M₂ := ∅, Z₁ := Z \ {zStar}, Z₂ := {zStar},
            disjoint_M := Finset.disjoint_empty_right M, union_M := Finset.union_empty M,
            disjoint_Z := Finset.disjoint_sdiff.symm,
            union_Z := Finset.sdiff_union_of_subset
              (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hzStar).1),
            nonempty_left := Or.inl hM_ne,
            nonempty_right := Or.inr (Finset.singleton_nonempty zStar) }
        have hcard1 := card_sdiff_partEffectDetSet_le_one_left π zStar rfl rfl
        have hcard2 : 1 ≤ (Ze₀ \ partEffectDetSet π₀).card := by
          obtain ⟨z₂, hz₂⟩ := Or.resolve_left π₀.nonempty_right (by simp [hM2_ne])
          refine Finset.one_le_card.2 ⟨z₂, Finset.mem_sdiff.2 ⟨π₀.subset_Z_right hz₂, fun h0 ↦ ?_⟩⟩
          rw [mem_partEffectDetSet_iff', hM2_ne, hint_empty] at h0
          rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Finset.disjoint_left.1 π₀.disjoint_Z h1 hz₂
          · exact Finset.notMem_empty z₂ h2
        refine (InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z π).trans ?_
        rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN,
          intrinsicDiff_mechEffectRep_circNet_allOnes hN, Finset.inter_self]
        dsimp only [Ze₀] at hcard1 hcard2
        exact mul_le_mul hpow1 (Nat.cast_le.2 (hcard1.trans hcard2))
          (Nat.cast_nonneg _) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty] at hM1_ne
      let π : InformationTheory.MechBipartition M Z :=
        { M₁ := ∅, M₂ := M, Z₁ := {zStar}, Z₂ := Z \ {zStar},
          disjoint_M := Finset.disjoint_empty_left M, union_M := Finset.empty_union M,
          disjoint_Z := Finset.disjoint_sdiff,
          union_Z := by
            rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset
              (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hzStar).1),
          nonempty_left := Or.inr (Finset.singleton_nonempty zStar),
          nonempty_right := Or.inl hM_ne }
      have hcard1 := card_sdiff_partEffectDetSet_le_one_right π zStar rfl rfl
      have hcard2 : 1 ≤ (Ze₀ \ partEffectDetSet π₀).card := by
        obtain ⟨z₁, hz₁⟩ := Or.resolve_left π₀.nonempty_left (by simp [hM1_ne])
        refine Finset.one_le_card.2 ⟨z₁, Finset.mem_sdiff.2 ⟨π₀.subset_Z_left hz₁, fun h0 ↦ ?_⟩⟩
        rw [mem_partEffectDetSet_iff', hM1_ne, hint_empty] at h0
        rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.notMem_empty z₁ h2
        · exact Finset.disjoint_left.1 π₀.disjoint_Z hz₁ h1
      refine (InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z π).trans ?_
      rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN,
        intrinsicDiff_mechEffectRep_circNet_allOnes hN, Finset.inter_self]
      dsimp only [Ze₀] at hcard1 hcard2
      exact mul_le_mul hpow1 (Nat.cast_le.2 (hcard1.trans hcard2))
        (Nat.cast_nonneg _) (by positivity)
  · push Not at hZ_pos
    exact hZ_pos.trans ((by norm_num : (0 : ℝ) ≤ 1).trans
      (one_le_mechPhiEffectPurview_arc hN a hL))

private lemma isCongruentMaxPair_circNet_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (a : ZMod N) {L : ℕ} (hL : 3 ≤ L) :
    InformationTheory.IsCongruentMaxPair (circNet N) (allOnes N) (arcAt N a L)
      ((arcAt N a L).biUnion (circWindow N)) (fun _ ↦ true)
      (interiorUnits N (arcAt N a L)) (fun _ ↦ true) := by
  let M := arcAt N a L; let Zc₀ := M.biUnion (circWindow N); let Ze₀ := interiorUnits N M
  have hM_card : 3 ≤ M.card := by
    dsimp only [M]; by_cases hLN : L ≤ N
    · rw [card_arcAt_of_le a hLN]; exact hL
    · rw [arcAt_eq_univ_of_ge a (by omega : N ≤ L), Finset.card_univ, ZMod.card]; exact hN
  have hne_c : Nonempty (InformationTheory.MechBipartition M Zc₀) :=
    nonempty_mechBipartition_of_two_le_card (by omega) Zc₀
  have hne_e : Nonempty (InformationTheory.MechBipartition M Ze₀) :=
    nonempty_mechBipartition_of_two_le_card (by omega) Ze₀
  rw [InformationTheory.isCongruentMaxPair_def]; dsimp only
  have hm_eq : (fun i : M ↦ allOnes N i.1) = fun _ ↦ true := rfl
  rw [hm_eq]
  refine ⟨mechPhiCausePurview_arc_eq_mechPhiC hN h3 a hL,
    mechPhiEffectPurview_arc_eq_mechPhiE hN a hL,
    isMaxPurviewState_cause_allOnes hN h3 M Zc₀ hne_c,
    isMaxPurviewState_effect_allOnes hN M Ze₀ hne_e, ?_, ?_, ?_⟩ <;>
  · intro z b₁ b₂ h1 h2
    obtain ⟨_, hb1⟩ := (InformationTheory.mem_statedUnits_iff _ _ _).1 h1
    obtain ⟨_, hb2⟩ := (InformationTheory.mem_statedUnits_iff _ _ _).1 h2
    exact hb1.symm.trans hb2

private lemma mechPhiD_map {N : ℕ} [NeZero N] (M' : Finset (ZMod N))
    {M : Finset ↥(Finset.univ : Finset (ZMod N))}
    (hM : M.map (finsetUnivEquiv (α := ZMod N)).toEmbedding = M') :
    InformationTheory.mechPhiD (circNet N)
        (M.map (finsetUnivEquiv (α := ZMod N)).toEmbedding)
        (transportState finsetUnivEquiv M (fun _ ↦ true)) =
      InformationTheory.mechPhiD (circNet N) M' (fun _ ↦ true) := by subst hM; rfl

private lemma mechPhiD_condSubstrate_univ (N : ℕ) [NeZero N] (u : State N) (M : Finset (ZMod N)) :
    InformationTheory.mechPhiD
        ((circNet N).condSubstrate Finset.univ u)
        ((Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ M)
        (fun j ↦ allOnes N j.1.1) =
      InformationTheory.mechPhiD (circNet N) M (fun _ ↦ true) := by
  let e := finsetUnivEquiv (α := ZMod N)
  let MU := (Finset.univ : Finset (ZMod N)).attach.filter (fun i ↦ i.1 ∈ M)
  have hMU_map : MU.map e.toEmbedding = M := by ext z; simp [MU, e, finsetUnivEquiv]
  have harg : (fun j : MU ↦ allOnes N j.1.1) = fun _ : MU ↦ true := rfl
  rw [harg, transport_mechPhiD e (condSubstrate_univ_htpm N u) MU (fun _ ↦ true)]
  exact mechPhiD_map M hMU_map

private lemma isCongruentMaxPair_map_true {N : ℕ} [NeZero N] (M' Zc' Ze' : Finset (ZMod N))
    {M Zc Ze : Finset ↥(Finset.univ : Finset (ZMod N))}
    (hM : M.map (finsetUnivEquiv (α := ZMod N)).toEmbedding = M')
    (hZc : Zc.map (finsetUnivEquiv (α := ZMod N)).toEmbedding = Zc')
    (hZe : Ze.map (finsetUnivEquiv (α := ZMod N)).toEmbedding = Ze') :
    InformationTheory.IsCongruentMaxPair (circNet N) (allOnes N)
        (M.map (finsetUnivEquiv (α := ZMod N)).toEmbedding)
        (Zc.map (finsetUnivEquiv (α := ZMod N)).toEmbedding)
        (transportState finsetUnivEquiv Zc (fun _ ↦ true))
        (Ze.map (finsetUnivEquiv (α := ZMod N)).toEmbedding)
        (transportState finsetUnivEquiv Ze (fun _ ↦ true)) ↔
      InformationTheory.IsCongruentMaxPair (circNet N) (allOnes N)
        M' Zc' (fun _ ↦ true) Ze' (fun _ ↦ true) := by subst hM; subst hZc; subst hZe; rfl

end SubstrateTransport

/-- Every contiguous arc `arcAt N a L` with `3 ≤ L` is a distinction mechanism of `circNet N`
on `Finset.univ` at the all-ones state whenever `3 ≤ N` and `¬ (3 ∣ N)`. -/
theorem isDistinctionMech_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N)) (u : State N)
    (a : ZMod N) {L : ℕ} (hL : 3 ≤ L) :
    InformationTheory.IsDistinctionMech (circNet N) Finset.univ u (allOnes N) (arcAt N a L) := by
  rw [InformationTheory.isDistinctionMech_def]; dsimp only
  let e := finsetUnivEquiv (α := ZMod N)
  refine ⟨Finset.subset_univ _, ⟨a, (mem_arcAt_iff N a a L).2 ⟨0, by omega, by simp⟩⟩, ?_, ?_⟩
  · rw [mechPhiD_condSubstrate_univ, InformationTheory.mechPhiD_def]
    refine lt_min (lt_of_lt_of_le zero_lt_one (one_le_mechPhiE_arc hN a hL)) ?_
    exact lt_of_lt_of_le (by positivity)
      ((one_div_two_pow_le_mechPhiCausePurview_arc hN h3 a hL).trans
        (InformationTheory.mechPhiCausePurview_le_mechPhiC _ _ _ _))
  · let MU := (Finset.univ : Finset (ZMod N)).attach.filter (fun i ↦ i.1 ∈ arcAt N a L)
    let ZcU := ((arcAt N a L).biUnion (circWindow N)).map e.symm.toEmbedding
    let ZeU := (interiorUnits N (arcAt N a L)).map e.symm.toEmbedding
    have hMU_map : MU.map e.toEmbedding = arcAt N a L := by ext z; simp [MU, e, finsetUnivEquiv]
    have hZc_map : ZcU.map e.toEmbedding = (arcAt N a L).biUnion (circWindow N) := by
      ext z; simp [ZcU]
    have hZe_map : ZeU.map e.toEmbedding = interiorUnits N (arcAt N a L) := by ext z; simp [ZeU]
    refine ⟨ZcU, fun _ ↦ true, ZeU, fun _ ↦ true, ?_⟩
    rw [transport_isCongruentMaxPair e (condSubstrate_univ_htpm N u)]
    have h1 : (fun b : ZMod N ↦ (fun j : ↥(Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1)
        (e.symm b)) = allOnes N := rfl
    rw [h1, isCongruentMaxPair_map_true _ _ _ hMU_map hZc_map hZe_map]
    exact isCongruentMaxPair_circNet_arc hN h3 a hL

/-- Any congruent maximizing cause-effect purview pair `(Zc, zc, Ze, ze)` for `arcAt N a L`
(`3 ≤ L`) assigns state `true` in its support to every unit `z ∈ arcAt N a L`. -/
theorem mem_support_of_isCongruentMaxPair_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (u : State N) (a : ZMod N) {L : ℕ} (hL : 3 ≤ L)
    {Zc : Finset ↥(Finset.univ : Finset (ZMod N))}
    {zc : Zc → Bool}
    {Ze : Finset ↥(Finset.univ : Finset (ZMod N))}
    {ze : Ze → Bool}
    (hpair : InformationTheory.IsCongruentMaxPair
      ((circNet N).condSubstrate Finset.univ u)
      (fun j : ↥(Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1)
      ((Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ arcAt N a L)
      Zc zc Ze ze)
    {z : ZMod N} (hz : z ∈ arcAt N a L) :
    (⟨⟨z, Finset.mem_univ z⟩, true⟩ :
      InformationTheory.PurviewState ↥(Finset.univ : Finset (ZMod N))) ∈
      InformationTheory.distinctionSupport Zc zc Ze ze := by
  let e := finsetUnivEquiv (α := ZMod N)
  have hpair₀ := (transport_isCongruentMaxPair e (condSubstrate_univ_htpm N u)
    (fun j : ↥(Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1)
    ((Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ arcAt N a L)
    Zc zc Ze ze).1 hpair
  have hM_map : ((Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ arcAt N a L).map
      e.toEmbedding = arcAt N a L := by ext w; simp [e, finsetUnivEquiv]
  have hs_eq : (fun b : ZMod N ↦ (fun j : ↥(Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1)
      (e.symm b)) = allOnes N := rfl
  have hm_eq : (fun i : arcAt N a L ↦ allOnes N i.1) = fun _ ↦ true := rfl
  rw [hM_map, hs_eq, InformationTheory.isCongruentMaxPair_def, hm_eq] at hpair₀
  obtain ⟨hZc_max, _, _, _, _, hcongr_c, _⟩ := hpair₀
  have hphiC_pos : 0 < InformationTheory.mechPhiCausePurview (circNet N) (arcAt N a L)
      (fun _ ↦ true) (Zc.map e.toEmbedding) := by
    rw [hZc_max]
    exact lt_of_lt_of_le (by positivity)
      ((one_div_two_pow_le_mechPhiCausePurview_arc hN h3 a hL).trans
        (InformationTheory.mechPhiCausePurview_le_mechPhiC _ _ _ _))
  have hz_map : z ∈ Zc.map e.toEmbedding :=
    biUnion_circWindow_subset_of_pos_mechPhiCausePurview hN h3 (arcAt N a L)
      (Zc.map e.toEmbedding) hphiC_pos (Finset.mem_biUnion.2 ⟨z, hz, by simp⟩)
  have hz_Zc : ⟨z, Finset.mem_univ z⟩ ∈ Zc := by
    rcases Finset.mem_map.1 hz_map with ⟨i, hi, hiz⟩
    have hieq : i = ⟨z, Finset.mem_univ z⟩ := Subtype.ext hiz
    rwa [← hieq]
  have hval_true : zc ⟨⟨z, Finset.mem_univ z⟩, hz_Zc⟩ = true := by
    have h1 : (z, transportState e Zc zc ⟨z, hz_map⟩) ∈
        InformationTheory.statedUnits (Zc.map e.toEmbedding) (transportState e Zc zc) :=
      (InformationTheory.mem_statedUnits_iff _ _ _).2 ⟨hz_map, rfl⟩
    have h2 : (z, true) ∈ InformationTheory.statedUnits (arcAt N a L) (fun _ ↦ true) :=
      (InformationTheory.mem_statedUnits_iff _ _ _).2 ⟨hz, rfl⟩
    exact (congrArg zc (Subtype.ext (Subtype.ext rfl))).symm.trans
      (hcongr_c z (transportState e Zc zc ⟨z, hz_map⟩) true h1 h2)
  rw [InformationTheory.distinctionSupport_def, Finset.mem_union]
  exact Or.inl ((InformationTheory.mem_statedUnits_iff Zc zc _).2 ⟨hz_Zc, hval_true⟩)

/-- Mechanism integrated information lower bound `(1 / 2) ^ N ≤ mechPhiD` for every contiguous
arc `arcAt N a L` with `3 ≤ L` when `3 ≤ N` and `¬ (3 ∣ N)`. -/
theorem one_div_two_pow_le_mechPhiD_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : ¬ (3 ∣ N))
    (u : State N) (a : ZMod N) {L : ℕ} (hL : 3 ≤ L) :
    (1 / 2 : ℝ) ^ N ≤
      InformationTheory.mechPhiD
        ((circNet N).condSubstrate Finset.univ u)
        ((Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ arcAt N a L)
        (fun j ↦ allOnes N j.1.1) := by
  rw [mechPhiD_condSubstrate_univ, InformationTheory.mechPhiD_def]
  refine le_min ((pow_le_one₀ (by norm_num) (by norm_num)).trans (one_le_mechPhiE_arc hN a hL)) ?_
  exact (one_div_two_pow_le_mechPhiCausePurview_arc hN h3 a hL).trans
    (InformationTheory.mechPhiCausePurview_le_mechPhiC _ _ _ _)

/-! ### 5. Classification and Exact Count of Distinction Mechanisms (`prop:onlyarcs`) -/

/-- For `4 ≤ N` with `¬ (3 ∣ N)`, a subset `M ⊆ ZMod N` is a distinction mechanism of `circNet N`
at the all-ones state if and only if `M = Finset.univ` or `M = arcAt N a L` for some `a` and
`3 ≤ L ≤ N - 1`. -/
theorem isDistinctionMech_iff_arc {N : ℕ} [NeZero N] (hN : 4 ≤ N) (h3 : ¬ (3 ∣ N))
    (u : State N) (M : Finset (ZMod N)) :
    InformationTheory.IsDistinctionMech (circNet N) Finset.univ u (allOnes N) M ↔
      M = Finset.univ ∨ ∃ (a : ZMod N) (L : ℕ), 3 ≤ L ∧ L ≤ N - 1 ∧ M = arcAt N a L := by
  constructor
  · intro hM
    rw [InformationTheory.isDistinctionMech_def] at hM
    obtain ⟨_, _, hphiD_pos, _⟩ := hM
    rw [mechPhiD_condSubstrate_univ] at hphiD_pos
    have hphiE_pos : 0 < InformationTheory.mechPhiE (circNet N) M (fun _ ↦ true) :=
      lt_of_lt_of_le hphiD_pos (InformationTheory.mechPhiD_le_mechPhiE _ _ _)
    obtain ⟨hD_ne, hD_cover, hD_irred⟩ :=
      interior_irreducible_of_pos_mechPhiE (by omega : 3 ≤ N) M hphiE_pos
    exact eq_univ_or_arcAt_of_interior_irreducible M hD_ne hD_cover hD_irred
  · rintro (rfl | ⟨a, L, hL_lo, _, rfl⟩)
    · have hM : (Finset.univ : Finset (ZMod N)) = arcAt N 0 N :=
        (arcAt_eq_univ_of_ge (0 : ZMod N) (le_refl N)).symm
      rw (occs := .pos [2]) [hM]
      exact isDistinctionMech_arc (by omega : 3 ≤ N) h3 u 0 (by omega : 3 ≤ N)
    · exact isDistinctionMech_arc (by omega : 3 ≤ N) h3 u a hL_lo

/-- For `4 ≤ N` with `¬ (3 ∣ N)`, the number of distinction mechanisms of `circNet N` at the
all-ones state is `N * (N - 3) + 1`. -/
theorem card_distinctionMechs_circNet {N : ℕ} [NeZero N] (hN : 4 ≤ N) (h3 : ¬ (3 ∣ N))
    (u : State N) :
    (InformationTheory.distinctionMechs
      ((circNet N).condSubstrate Finset.univ u)
      (fun j : ↥(Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1)).card =
      N * (N - 3) + 1 := by
  let e := (finsetUnivEquiv (α := ZMod N)).symm
  let arcs : Finset (Finset (ZMod N)) :=
    (Finset.univ ×ˢ Finset.Ico 3 N).image fun p : ZMod N × ℕ ↦ arcAt N p.1 p.2
  let allMechs : Finset (Finset (ZMod N)) := insert Finset.univ arcs
  have hmechs_eq : InformationTheory.distinctionMechs
      ((circNet N).condSubstrate Finset.univ u)
      (fun j : ↥(Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1) =
      allMechs.image (fun M ↦ M.map e.toEmbedding) := by
    ext MU
    simp only [InformationTheory.mem_distinctionMechs_iff, Finset.mem_image, allMechs,
      Finset.mem_insert, arcs, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · intro hMU
      let M := MU.map finsetUnivEquiv.toEmbedding
      have hMU_eq : MU = M.map e.toEmbedding := by ext i; simp [M, e, finsetUnivEquiv]
      have hdist : InformationTheory.IsDistinctionMech (circNet N) Finset.univ u (allOnes N) M := by
        rw [InformationTheory.isDistinctionMech_iff_mem_distinctionMechs _ _ _ _
          (Finset.subset_univ M), InformationTheory.mem_distinctionMechs_iff]
        have hfilt : (Finset.univ : Finset (ZMod N)).attach.filter (fun i ↦ i.1 ∈ M) = MU := by
          ext i; simp [M, finsetUnivEquiv]
        rwa [hfilt]
      rcases (isDistinctionMech_iff_arc hN h3 u M).1 hdist with hu | ⟨a, L, hL_lo, hL_hi, hM_eq⟩
      · exact ⟨Finset.univ, Or.inl rfl, by
          calc Finset.univ.map e.toEmbedding = M.map e.toEmbedding := by rw [hu]
            _ = MU := hMU_eq.symm⟩
      · exact ⟨arcAt N a L, Or.inr ⟨⟨a, L⟩, ⟨hL_lo, by omega⟩, rfl⟩, by rw [← hM_eq, ← hMU_eq]⟩
    · rintro ⟨M, hM_mem, rfl⟩
      have hdist : InformationTheory.IsDistinctionMech (circNet N) Finset.univ u (allOnes N) M := by
        rw [isDistinctionMech_iff_arc hN h3 u M]
        rcases hM_mem with rfl | ⟨⟨a, L⟩, ⟨hL_lo, hL_hi⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, L, hL_lo, by omega, rfl⟩
      rw [InformationTheory.isDistinctionMech_iff_mem_distinctionMechs _ _ _ _
        (Finset.subset_univ M), InformationTheory.mem_distinctionMechs_iff] at hdist
      have hfilt : (Finset.univ : Finset (ZMod N)).attach.filter (fun i ↦ i.1 ∈ M) =
          M.map e.toEmbedding := by ext i; simp [e, finsetUnivEquiv]
      rwa [hfilt] at hdist
  have huniv_notMem : (Finset.univ : Finset (ZMod N)) ∉ arcs := by
    simp only [arcs, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    rintro ⟨⟨a, L⟩, ⟨_, hLN⟩, heq⟩
    have hcard := congrArg Finset.card heq
    rw [card_arcAt_of_le a (by omega), Finset.card_univ, ZMod.card] at hcard; omega
  have harcs_card : arcs.card = N * (N - 3) := by
    dsimp only [arcs]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, ZMod.card, Nat.card_Ico]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product, Finset.coe_univ, Set.univ_prod, Set.mem_preimage,
      Finset.mem_coe, Finset.mem_Ico] at hp₁ hp₂
    obtain ⟨ha, hL⟩ := arcAt_injOn (by omega : 1 ≤ p₁.2) (by omega : p₁.2 ≤ N - 1)
      (by omega : p₂.2 ≤ N - 1) heq
    exact Prod.ext ha hL
  rw [hmechs_eq, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding),
    Finset.card_insert_of_notMem huniv_notMem, harcs_card]

end Papers.arxiv_2610_02219
