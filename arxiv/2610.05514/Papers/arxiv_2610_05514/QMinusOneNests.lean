module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05514.ZeroInftyBundle
public import Papers.arxiv_2610_05514.NestsAndComplexes

/-!
# Section 6 (Part II): Orbit Characterization of $(q - 1)$-Nests (Proposition 6.2)

Formalization of the $H$-orbit construction $D^H$ for a circle $D$ purely secant to the
$\{0, \infty\}$-bundle $B$, **Proposition 6.2** characterizing when $D^H$ forms
a $(q - 1)$-nest, and the covered-point characterization of $D^H$ via secant bundle circles from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.bundleOrbit`: the orbit $D^H = \{ \xi^i(D) : 0 \le i < q - 1 \}$ under
  the cyclic group $H = \langle x \mapsto \beta^{q+1} x \rangle$.
* `Papers.arxiv_2610_05514.bundleOrbit_11b_isTNest`: for any $b \in F$ with $b(b+1)$ a nonzero
  square, the $H$-orbit of $C(1, 1, b)$ is a $(q - 1)$-nest.
* `Papers.arxiv_2610_05514.bundleOrbit_isTNest_iff`: **Proposition 6.2**,
  showing that for a purely secant circle $D$ to $B$ ($q$ odd), $D^H$ is a $(q - 1)$-nest if and
  only if $D$ is conjugate under $x \mapsto d x$ ($d \in K^\times$) to $C(1, 1, b)$ with $b(b+1)$ a
  nonzero square in $F$.
* `Papers.arxiv_2610_05514.mem_nestPoints_bundleOrbit_iff`: a point $z \notin \{0, \infty\}$ lies
  in the point union of $D^H$ if and only if $D$ is secant to the unique bundle circle in $B$
  passing through $0, \infty, z$.
-/

@[expose] public section

open scoped OnePoint

namespace Papers.arxiv_2610_05514

section BundleOrbits

variable {K : Type*} [Field K]

private lemma mem_circleEquiv_iff {σ : K ≃+* K}
    {φ : (CircleGeometry.miquelianPlane σ).Aut}
    (hφ : (CircleGeometry.miquelianPlane σ).IsIso (CircleGeometry.miquelianPlane σ) φ.toIso)
    (c : CircleGeometry.MiquelianCircle σ) (z : OnePoint K) :
    z ∈ (φ.circleEquiv c).1 ↔ φ.pointEquiv.symm z ∈ c.1 := by
  have h := hφ.mem_circleSet_iff (φ.pointEquiv.symm z) c
  simpa [Equiv.apply_symm_apply] using h

/-- The $H$-orbit $D^H = \{ \xi^i(D) : i \in \mathrm{Fin}(q - 1) \}$ of a circle $D$ in $M(q)$
under the cyclic group $H = \langle x \mapsto \beta^{q+1} x \rangle$ (Section 6). -/
noncomputable def bundleOrbit (σ : K ≃+* K) (β : Kˣ)
    (D : CircleGeometry.MiquelianCircle σ) : Set (CircleGeometry.MiquelianCircle σ) :=
  Set.range fun i : Fin (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) ↦
    ((bundleCyclicGen σ β ^ i.1).1.circleEquiv D)

lemma bundleOrbit_def (σ : K ≃+* K) (β : Kˣ)
    (D : CircleGeometry.MiquelianCircle σ) :
    bundleOrbit σ β D =
      Set.range fun i : Fin (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) ↦
        ((bundleCyclicGen σ β ^ i.1).1.circleEquiv D) := rfl

/-- Scaling by `pglAut σ (affPGL d 0)` commutes with taking $H$-orbits. -/
theorem bundleOrbit_affPGL_zero (σ : K ≃+* K) (β d : Kˣ)
    (D : CircleGeometry.MiquelianCircle σ) :
    bundleOrbit σ β ((CircleGeometry.pglAut σ (CircleGeometry.affPGL d 0)).1.circleEquiv D) =
      (CircleGeometry.pglAut σ (CircleGeometry.affPGL d 0)).1.circleEquiv ''
        bundleOrbit σ β D := by
  let γ : (CircleGeometry.miquelianPlane σ).autSubgroup :=
    ⟨CircleGeometry.pglAut σ (CircleGeometry.affPGL d 0),
      CircleGeometry.pglAut_mem_autSubgroup σ _⟩
  let gen := bundleCyclicGen σ β
  have hcomm_pow : ∀ i : ℕ, γ * (gen ^ i) = (gen ^ i) * γ := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      calc γ * (gen ^ (n + 1)) = (γ * (gen ^ n)) * gen := by rw [pow_succ, mul_assoc]
        _ = ((gen ^ n) * γ) * gen := by rw [ih]
        _ = (gen ^ n) * (γ * gen) := by rw [mul_assoc]
        _ = (gen ^ n) * (gen * γ) := by rw [bundleCyclicGen_comm_affPGL_zero σ β d]
        _ = (gen ^ (n + 1)) * γ := by rw [← mul_assoc, ← pow_succ]
  ext E
  simp only [bundleOrbit, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(bundleCyclicGen σ β ^ i.1).1.circleEquiv D, ⟨i, rfl⟩, ?_⟩
    have h := congrArg (fun g : (CircleGeometry.miquelianPlane σ).autSubgroup ↦ g.1.circleEquiv D)
      (hcomm_pow i.1)
    simpa only [Subgroup.coe_mul, CircleGeometry.Aut.mul_circleEquiv_apply, γ, gen] using h
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    have h := congrArg (fun g : (CircleGeometry.miquelianPlane σ).autSubgroup ↦ g.1.circleEquiv D)
      (hcomm_pow i.1)
    simpa only [Subgroup.coe_mul, CircleGeometry.Aut.mul_circleEquiv_apply, γ, gen] using h.symm

/-- If $D$ is purely secant to $B$ and its $H$-orbit has full size $q - 1$, then $D^H$ is a
$(q - 1)$-nest (Section 6). -/
theorem bundleOrbit_isTNest_of_ncard_eq [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    {D : CircleGeometry.MiquelianCircle σ} (hD : IsPurelySecantToBundle σ D)
    (hcard : (bundleOrbit σ β D).ncard = Nat.card (CircleGeometry.miquelianSubfield σ) - 1) :
    IsTNest σ (bundleOrbit σ β D) (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  have _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  have _ : Fintype (OnePoint K) := Fintype.ofFinite _
  let q := Nat.card (CircleGeometry.miquelianSubfield σ)
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q - 1 := by omega
  let f : Fin (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) →
      CircleGeometry.MiquelianCircle σ :=
    fun i ↦ (bundleCyclicGen σ β ^ i.1).1.circleEquiv D
  have hf_inj : Function.Injective f := by
    have himg_card : (Finset.univ.image f).card =
        (Finset.univ : Finset (Fin (Nat.card (CircleGeometry.miquelianSubfield σ) - 1))).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.card_fin]
      exact hcard
    exact fun i j hij ↦
      Finset.card_image_iff.mp himg_card (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨fun z ↦ ?_, hcard⟩
  by_cases hz_mem : ∃ E ∈ bundleOrbit σ β D, z ∈ E.1
  · right
    obtain ⟨E₀, ⟨i₀, rfl⟩, hzE₀⟩ := hz_mem
    have hz0 : z ≠ ((0 : K) : OnePoint K) := by
      rintro rfl
      have hz_pre : ((bundleCyclicGen σ β ^ i₀.1).1.pointEquiv.symm ((0 : K) : OnePoint K)) ∈ D.1 :=
        (mem_circleEquiv_iff (bundleCyclicGen σ β ^ i₀.1).2 _ _).mp hzE₀
      rw [(bundleCyclicGen σ β ^ i₀.1).1.pointEquiv.symm_apply_eq.mpr
        (bundleCyclicGen_pow_apply_zero σ β i₀.1).symm] at hz_pre
      exact hD.1 hz_pre
    have hzinf : z ≠ ∞ := by
      rintro rfl
      have hz_pre : ((bundleCyclicGen σ β ^ i₀.1).1.pointEquiv.symm ∞) ∈ D.1 :=
        (mem_circleEquiv_iff (bundleCyclicGen σ β ^ i₀.1).2 _ _).mp hzE₀
      rw [(bundleCyclicGen σ β ^ i₀.1).1.pointEquiv.symm_apply_eq.mpr
        (bundleCyclicGen_pow_apply_infty σ β i₀.1).symm] at hz_pre
      exact hD.2.1 hz_pre
    obtain ⟨C, ⟨hC_mem, hzC⟩, -⟩ := existsUnique_zeroInftyBundle_mem hσ hz0 hzinf
    have hCD_card : (D.1 ∩ C.1).ncard = 2 := by
      rcases hD.2.2 C hC_mem with h0 | h2
      · exfalso
        have hw : (bundleCyclicGen σ β ^ i₀.1).1.pointEquiv.symm z ∈ D.1 ∩ C.1 := by
          refine ⟨(mem_circleEquiv_iff (bundleCyclicGen σ β ^ i₀.1).2 _ _).mp hzE₀, ?_⟩
          have hz_in_img : z ∈ ((bundleCyclicGen σ β ^ i₀.1).1.circleEquiv C).1 := by
            rwa [bundleCyclicGen_pow_fixes_bundle hσ hβ i₀.1 hC_mem]
          exact (mem_circleEquiv_iff (bundleCyclicGen σ β ^ i₀.1).2 _ _).mp hz_in_img
        have hne : (D.1 ∩ C.1).Nonempty := ⟨_, hw⟩
        have hpos : 0 < (D.1 ∩ C.1).ncard := hne.ncard_pos
        omega
      · exact h2
    have hmem_iff : ∀ E : CircleGeometry.MiquelianCircle σ,
        E ∈ bundleOrbit σ β D ↔ ∃ i, f i = E := fun _ ↦ Iff.rfl
    let g : { E ∈ bundleOrbit σ β D | z ∈ E.1 } → (D.1 ∩ C.1 : Set (OnePoint K)) :=
      fun E ↦
        let hE : ∃ i, f i = E.1 := (hmem_iff E.1).mp E.2.1
        ⟨(bundleCyclicGen σ β ^ (Classical.choose hE).1).1.pointEquiv.symm z, by
          have hz_in :
              z ∈ ((bundleCyclicGen σ β ^ (Classical.choose hE).1).1.circleEquiv D).1 := by
            change z ∈ (f (Classical.choose hE)).1
            rw [Classical.choose_spec hE]
            exact E.2.2
          refine ⟨(mem_circleEquiv_iff
            (bundleCyclicGen σ β ^ (Classical.choose hE).1).2 _ _).mp hz_in, ?_⟩
          have hz_inC :
              z ∈ ((bundleCyclicGen σ β ^ (Classical.choose hE).1).1.circleEquiv C).1 := by
            rwa [bundleCyclicGen_pow_fixes_bundle hσ hβ _ hC_mem]
          exact (mem_circleEquiv_iff
            (bundleCyclicGen σ β ^ (Classical.choose hE).1).2 _ _).mp hz_inC⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun E₁ E₂ h ↦ ?_, fun ⟨p, hpD, hpC⟩ ↦ ?_⟩
      · have hE₁ : ∃ i, f i = E₁.1 := (hmem_iff E₁.1).mp E₁.2.1
        have hE₂ : ∃ i, f i = E₂.1 := (hmem_iff E₂.1).mp E₂.2.1
        have hp_eq : (bundleCyclicGen σ β ^ (Classical.choose hE₁).1).1.pointEquiv.symm z =
            (bundleCyclicGen σ β ^ (Classical.choose hE₂).1).1.pointEquiv.symm z :=
          congrArg Subtype.val h
        let p₀ := (bundleCyclicGen σ β ^ (Classical.choose hE₁).1).1.pointEquiv.symm z
        have hz1 : (bundleCyclicGen σ β ^ (Classical.choose hE₁).1).1.pointEquiv p₀ = z :=
          (bundleCyclicGen σ β ^ (Classical.choose hE₁).1).1.pointEquiv.apply_symm_apply z
        have hz2 : (bundleCyclicGen σ β ^ (Classical.choose hE₂).1).1.pointEquiv p₀ = z := by
          dsimp only [p₀]; rw [hp_eq]
          exact (bundleCyclicGen σ β ^ (Classical.choose hE₂).1).1.pointEquiv.apply_symm_apply z
        have hp₀D : p₀ ∈ D.1 := by
          have hz_in :
              z ∈ ((bundleCyclicGen σ β ^ (Classical.choose hE₁).1).1.circleEquiv D).1 := by
            change z ∈ (f (Classical.choose hE₁)).1
            rw [Classical.choose_spec hE₁]
            exact E₁.2.2
          exact (mem_circleEquiv_iff
            (bundleCyclicGen σ β ^ (Classical.choose hE₁).1).2 _ _).mp hz_in
        have hp₀0 : p₀ ≠ ((0 : K) : OnePoint K) := fun h0 ↦ hD.1 (h0 ▸ hp₀D)
        have hp₀inf : p₀ ≠ ∞ := fun hinf ↦ hD.2.1 (hinf ▸ hp₀D)
        have hi_eq : Classical.choose hE₁ = Classical.choose hE₂ :=
          bundleCyclicGen_regular_on_bundle hσ hβ hp₀0 hp₀inf (hz1.trans hz2.symm)
        apply Subtype.ext
        have h1 : f (Classical.choose hE₁) = E₁.1 := Classical.choose_spec hE₁
        have h2 : f (Classical.choose hE₂) = E₂.1 := Classical.choose_spec hE₂
        rw [← h1, ← h2, hi_eq]
      · have hp0 : p ≠ ((0 : K) : OnePoint K) := fun h0 ↦ hD.1 (h0 ▸ hpD)
        have hpinf : p ≠ ∞ := fun hinf ↦ hD.2.1 (hinf ▸ hpD)
        obtain ⟨i, hi⟩ :=
          bundleCyclicGen_transitive_on_bundle hσ hβ hC_mem hpC hp0 hpinf hzC hz0 hzinf
        let E := (bundleCyclicGen σ β ^ i.1).1.circleEquiv D
        have hE_orb : E ∈ bundleOrbit σ β D := ⟨i, rfl⟩
        have hzE : z ∈ E.1 := by
          change z ∈ ((bundleCyclicGen σ β ^ i.1).1.circleEquiv D).1
          rw [mem_circleEquiv_iff (bundleCyclicGen σ β ^ i.1).2, ← hi,
            (bundleCyclicGen σ β ^ i.1).1.pointEquiv.symm_apply_apply]
          exact hpD
        refine ⟨⟨E, hE_orb, hzE⟩, Subtype.ext ?_⟩
        have hE : ∃ j, f j = E := (hmem_iff E).mp hE_orb
        have hi_choose : Classical.choose hE = i :=
          hf_inj (Classical.choose_spec hE)
        change (bundleCyclicGen σ β ^ (Classical.choose hE).1).1.pointEquiv.symm z = p
        rw [hi_choose, ← hi, (bundleCyclicGen σ β ^ i.1).1.pointEquiv.symm_apply_apply]
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective g hg_bij),
      Nat.card_coe_set_eq, hCD_card]
  · left
    have hemp : { E ∈ bundleOrbit σ β D | z ∈ E.1 } = ∅ := by
      ext E; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hE hzE ↦ hz_mem ⟨E, hE, hzE⟩
    rw [hemp, Set.ncard_empty]

/-- For $b \in F$ with $b(b+1)$ a nonzero square in $F$, the $H$-orbit of $C(1, 1, b)$ has full
cardinality $q - 1$ and forms a $(q - 1)$-nest (Section 6). -/
theorem bundleOrbit_11b_isTNest [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    (b : CircleGeometry.miquelianSubfield σ)
    (hd : (1 : K) * σ 1 + (1 : CircleGeometry.miquelianSubfield σ) * (b : K) ≠ 0)
    (s : CircleGeometry.miquelianSubfield σ) (hs0 : s ≠ 0) (hs : b * (b + 1) = s ^ 2) :
    IsTNest σ (bundleOrbit σ β (orrCircle hσ hd))
      (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  have _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  let F := CircleGeometry.miquelianSubfield σ
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq_mod : q % 2 = 1 := by
    dsimp only [q]
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two hodd
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q - 1 := by omega
  let m := (q - 1) / 2
  have hm2 : 2 * m = q - 1 := by dsimp only [m]; omega
  let D₀ := orrCircle hσ hd
  have hD₀_sec : IsPurelySecantToBundle σ D₀ := by
    refine (isPurelySecantToBundle_iff_affPGL hσ hodd D₀).mpr ⟨1, Or.inl ⟨b, hd, ⟨s, hs0, hs⟩, ?_⟩⟩
    have h1_act :
        (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).circleEquiv D₀ = D₀ := by
      apply Subtype.ext; ext z
      rw [mem_circleEquiv_iff (CircleGeometry.pglAut_mem_autSubgroup σ _)]
      have hpt :
          (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv z = z := by
        cases z with
        | infty => exact CircleGeometry.affPGL_smul_infty _ _
        | coe x =>
          change CircleGeometry.pglToPermHom K _ (x : OnePoint K) = (x : OnePoint K)
          rw [CircleGeometry.affPGL_smul_coe]; simp
      have hpt_symm :
          (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv.symm z = z :=
        (CircleGeometry.pglAut σ (CircleGeometry.affPGL (1 : Kˣ) 0)).pointEquiv.symm_apply_eq.mpr
          hpt.symm
      rw [hpt_symm]
    simp [h1_act, D₀]
  let gen := bundleCyclicGen σ β
  let f : Fin (q - 1) → CircleGeometry.MiquelianCircle σ :=
    fun i ↦ (gen ^ i.1).1.circleEquiv D₀
  have hf_inj : Function.Injective f := by
    intro i j hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this hij.symm (not_le.mp hle).le).symm
    let k := j.1 - i.1
    have hk_lt : k < q - 1 := by omega
    have hfix_k : (gen ^ k).1.circleEquiv D₀ = D₀ := by
      dsimp only [f] at hij
      have hj_eq : j.1 = i.1 + k := by omega
      rw [hj_eq, pow_add] at hij
      exact ((gen ^ i.1).1.circleEquiv.injective hij).symm
    by_cases hk0 : k = 0
    · exact Fin.ext (by omega)
    · exfalso
      obtain ⟨P, hPD₀⟩ := Set.nonempty_of_ncard_ne_zero (by
        rw [← Nat.card_coe_set_eq, (CircleGeometry.hasOrder_miquelianPlane hσ).1 D₀]; omega)
      have hP0 : P ≠ ((0 : K) : OnePoint K) := fun h ↦ hD₀_sec.1 (h ▸ hPD₀)
      have hPinf : P ≠ ∞ := fun h ↦ hD₀_sec.2.1 (h ▸ hPD₀)
      obtain ⟨C, ⟨hC_mem, hPC⟩, -⟩ := existsUnique_zeroInftyBundle_mem hσ hP0 hPinf
      have hCD₀_card : (D₀.1 ∩ C.1).ncard = 2 := by
        rcases hD₀_sec.2.2 C hC_mem with h0 | h2
        · exfalso
          have hne : (D₀.1 ∩ C.1).Nonempty := ⟨P, hPD₀, hPC⟩
          have hpos : 0 < (D₀.1 ∩ C.1).ncard := hne.ncard_pos
          omega
        · exact h2
      have hgkP_mem : (gen ^ k).1.pointEquiv P ∈ D₀.1 ∩ C.1 := by
        refine ⟨?_, ?_⟩
        · rw [← hfix_k]; exact ((gen ^ k).2.mem_circleSet_iff P D₀).mpr hPD₀
        · rw [← bundleCyclicGen_pow_fixes_bundle hσ hβ k hC_mem]
          exact ((gen ^ k).2.mem_circleSet_iff P C).mpr hPC
      have hgkP_ne : (gen ^ k).1.pointEquiv P ≠ P := by
        intro heq
        have hreg := bundleCyclicGen_regular_on_bundle hσ hβ hP0 hPinf
        have h0k : (⟨0, hq_pos⟩ : Fin (q - 1)) = ⟨k, hk_lt⟩ := by
          apply hreg
          change P = (gen ^ k).1.pointEquiv P
          exact heq.symm
        exact hk0 (congrArg Fin.val h0k).symm
      have hgk2P_mem : (gen ^ k).1.pointEquiv ((gen ^ k).1.pointEquiv P) ∈ D₀.1 ∩ C.1 := by
        refine ⟨?_, ?_⟩
        · rw [← hfix_k]; exact ((gen ^ k).2.mem_circleSet_iff _ D₀).mpr hgkP_mem.1
        · rw [← bundleCyclicGen_pow_fixes_bundle hσ hβ k hC_mem]
          exact ((gen ^ k).2.mem_circleSet_iff _ C).mpr hgkP_mem.2
      have hgk2P_eq : (gen ^ k).1.pointEquiv ((gen ^ k).1.pointEquiv P) = P := by
        by_contra hne_P
        have hne_gkP : (gen ^ k).1.pointEquiv ((gen ^ k).1.pointEquiv P) ≠
            (gen ^ k).1.pointEquiv P := fun h ↦ hgkP_ne ((gen ^ k).1.pointEquiv.injective h)
        have hsub3 : ({P, (gen ^ k).1.pointEquiv P,
            (gen ^ k).1.pointEquiv ((gen ^ k).1.pointEquiv P)} : Set (OnePoint K)) ⊆
              D₀.1 ∩ C.1 := by
          rintro w (rfl | rfl | rfl)
          · exact ⟨hPD₀, hPC⟩
          · exact hgkP_mem
          · exact hgk2P_mem
        have hcard3 : ({P, (gen ^ k).1.pointEquiv P,
            (gen ^ k).1.pointEquiv ((gen ^ k).1.pointEquiv P)} : Set (OnePoint K)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
          · simp only [Set.mem_singleton_iff]
            exact fun h ↦ hne_gkP h.symm
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨fun h ↦ hgkP_ne h.symm, fun h ↦ hne_P h.symm⟩
        have hle2 : 3 ≤ 2 := by
          calc 3 = _ := hcard3.symm
            _ ≤ (D₀.1 ∩ C.1).ncard := Set.ncard_le_ncard hsub3
            _ = 2 := hCD₀_card
        omega
      have hk_eq_m : k = m := by
        have hpow2k : (gen ^ (2 * k)).1.pointEquiv P = P := by
          have h2k_eq : 2 * k = k + k := by omega
          rw [h2k_eq, pow_add]
          exact hgk2P_eq
        have hmod_r : (gen ^ ((2 * k) % (q - 1))).1.pointEquiv P = P := by
          have hdiv_mod : 2 * k = (q - 1) * ((2 * k) / (q - 1)) + (2 * k) % (q - 1) :=
            (Nat.div_add_mod (2 * k) (q - 1)).symm
          rw [hdiv_mod, pow_add, pow_mul, bundleCyclicGen_pow_card hσ hβ, one_pow,
            one_mul] at hpow2k
          exact hpow2k
        have h0_mod : (⟨0, hq_pos⟩ : Fin (q - 1)) = ⟨(2 * k) % (q - 1), Nat.mod_lt _ hq_pos⟩ := by
          apply bundleCyclicGen_regular_on_bundle hσ hβ hP0 hPinf
          change P = (gen ^ ((2 * k) % (q - 1))).1.pointEquiv P
          exact hmod_r.symm
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h0_mod).symm
        have hc_pos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hp
          · omega
          · exact hp
        have hc_lt2 : c < 2 := by nlinarith
        have : c = 1 := by omega
        subst this; omega
      have hpow_m : (β.1 ^ (q + 1)) ^ m = -1 := by
        have hexp : (q + 1) * m = (q - 1) * (q + 1) / 2 := by
          have h1 : 2 * ((q + 1) * m) = (q - 1) * (q + 1) := by
            calc 2 * ((q + 1) * m) = (2 * m) * (q + 1) := by ring
              _ = (q - 1) * (q + 1) := by rw [hm2]
          omega
        rw [← pow_mul, hexp]
        have hcardK : Nat.card K - 1 = (q + 1) * (q - 1) := by
          rw [hσ.natCard_eq_sq]
          change q ^ 2 - 1 = (q + 1) * (q - 1)
          have hq1 : 1 ≤ q := Nat.one_le_of_lt (by omega : 0 < q)
          have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega : 0 < q)
          zify [hq2_ge1, hq1]; ring
        have heven : Even (Nat.card K - 1) := ⟨m * (q + 1), by rw [hcardK, ← hm2]; ring⟩
        have h2 : (β.1 ^ ((Nat.card K - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel heven.two_dvd, ← Units.val_pow_eq_pow_val,
            hβ.pow_eq_one, Units.val_one]
        rcases sq_eq_one_iff.mp h2 with h1 | hm1
        · exfalso
          have hu1 : β ^ ((Nat.card K - 1) / 2) = 1 := Units.ext (by simpa using h1)
          have hdvd := hβ.dvd_of_pow_eq_one _ hu1
          have hpos : 0 < Nat.card K - 1 := by rw [hcardK]; exact Nat.mul_pos (by omega) hq_pos
          have hcard_ge2 : 2 ≤ Nat.card K - 1 := by rw [hcardK]; nlinarith
          exact absurd (Nat.le_of_dvd (Nat.div_pos hcard_ge2 (by decide)) hdvd)
            (not_le.mpr (Nat.div_lt_self hpos (by decide)))
        · have hdiv_eq : (Nat.card K - 1) / 2 = (q - 1) * (q + 1) / 2 := by
            rw [hcardK, mul_comm (q + 1) (q - 1)]
          rwa [← hdiv_eq]
      have htwoF : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
      have htwoK : (2 : K) ≠ 0 := fun h ↦ htwoF (Subtype.ext h)
      have hquad_pt : ∀ z : K, ((z : K) : OnePoint K) ∈ D₀.1 →
          (b : K) * z ^ 2 + 1 = 0 := by
        intro z hzD₀
        have hneg_mem : ((-z : K) : OnePoint K) ∈ D₀.1 := by
          have hm_mem : (gen ^ k).1.pointEquiv ((z : K) : OnePoint K) ∈ D₀.1 := by
            rw [← hfix_k]; exact ((gen ^ k).2.mem_circleSet_iff ((z : K) : OnePoint K) D₀).mpr hzD₀
          rw [hk_eq_m, bundleCyclicGen_pow_apply_coe, hpow_m, neg_one_mul] at hm_mem
          exact hm_mem
        have hz1 : (b : K) * z * σ z - z - σ z - 1 = 0 := by
          simpa [D₀, coe_mem_orrCircleSet_iff] using hzD₀
        have hz2 : (b : K) * (-z) * σ (-z) - (-z) - σ (-z) - 1 = 0 := by
          simpa [D₀, coe_mem_orrCircleSet_iff] using hneg_mem
        have hsum : z + σ z = 0 := by
          have h2sum : 2 * (z + σ z) = 0 := by
            have hz2' : (b : K) * z * σ z + z + σ z - 1 = 0 := by
              rw [map_neg] at hz2; linear_combination hz2
            linear_combination hz2' - hz1
          exact (mul_eq_zero.mp h2sum).resolve_left htwoK
        have hσz : σ z = -z := eq_neg_of_add_eq_zero_right hsum
        rw [hσz] at hz1
        linear_combination -hz1
      cases P with
      | infty => exact hPinf rfl
      | coe x =>
        have hbx2 := hquad_pt x hPD₀
        have hD₀_ge4 : 4 ≤ D₀.1.ncard := by
          have hD₀_card := (CircleGeometry.hasOrder_miquelianPlane hσ).1 D₀
          change D₀.1.ncard = q + 1 at hD₀_card
          omega
        have hdiff_ne : (D₀.1 \ {((x : K) : OnePoint K), ((-x : K) : OnePoint K)}).Nonempty := by
          apply Set.nonempty_of_ncard_ne_zero
          have hle := Set.le_ncard_sdiff
            ({((x : K) : OnePoint K), ((-x : K) : OnePoint K)} : Set (OnePoint K)) D₀.1
          have hpair :
              ({((x : K) : OnePoint K), ((-x : K) : OnePoint K)} : Set (OnePoint K)).ncard ≤ 2 :=
            (Set.ncard_insert_le _ _).trans (by simp)
          omega
        obtain ⟨Q, hQD₀, hQn⟩ := hdiff_ne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hQn
        cases Q with
        | infty => exact hD₀_sec.2.1 hQD₀
        | coe y =>
          have hby2 := hquad_pt y hQD₀
          have hb0K : (b : K) ≠ 0 := by
            intro hb0; rw [hb0, zero_mul, zero_add] at hbx2; exact one_ne_zero hbx2
          have hy2_eq_x2 : y ^ 2 = x ^ 2 :=
            mul_left_cancel₀ hb0K (by linear_combination hby2 - hbx2)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2_eq_x2 with hyx | hynx
          · exact hQn.1 (congrArg _ hyx)
          · exact hQn.2 (congrArg _ hynx)
  have hcard : (bundleOrbit σ β D₀).ncard = q - 1 := by
    have himg : bundleOrbit σ β D₀ = (Finset.univ.image f : Set _) := by
      ext E
      simp only [bundleOrbit, f, gen, Set.mem_range, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩⟩
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  exact bundleOrbit_isTNest_of_ncard_eq hσ hβ hD₀_sec hcard

/-- **Proposition 6.2** (Section 6): let $D$ be a purely secant circle to the
$\{0, \infty\}$-bundle $B$ ($q$ odd). Then the $H$-orbit $D^H$ forms a $(q - 1)$-nest if and only
if $D$ is conjugate under $x \mapsto d x$ ($d \in K^\times$) to $C(1, 1, b)$ for some $b \in F$
with $b(b + 1)$ a nonzero square in $F$. -/
theorem bundleOrbit_isTNest_iff [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    {D : CircleGeometry.MiquelianCircle σ} (hD : IsPurelySecantToBundle σ D) :
    IsTNest σ (bundleOrbit σ β D) (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) ↔
      ∃ (dU : Kˣ) (b : CircleGeometry.miquelianSubfield σ)
        (hd : (1 : K) * σ 1 + (1 : CircleGeometry.miquelianSubfield σ) * (b : K) ≠ 0)
        (s : CircleGeometry.miquelianSubfield σ),
        s ≠ 0 ∧ b * (b + 1) = s ^ 2 ∧
        (CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)).1.circleEquiv D =
          orrCircle hσ hd := by
  classical
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  have _ : Finite (CircleGeometry.MiquelianCircle σ) := Subtype.finite
  have _ : Fintype (CircleGeometry.MiquelianCircle σ) := Fintype.ofFinite _
  let F := CircleGeometry.miquelianSubfield σ
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  let q := Nat.card F
  have hq_mod : q % 2 = 1 := by
    dsimp only [q]
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two hodd
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q - 1 := by omega
  let m := (q - 1) / 2
  have hm2 : 2 * m = q - 1 := by dsimp only [m]; omega
  constructor
  · intro hTNest
    obtain ⟨dU, hform⟩ := (isPurelySecantToBundle_iff_affPGL hσ hodd D).mp hD
    let γ := CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)
    rcases hform with ⟨b, hd, ⟨s, hs0, hs⟩, hγD_eq⟩ | ⟨a, b, hd, ha0, hb0, hγD_eq⟩
    · exact ⟨dU, b, hd, s, hs0, hs, hγD_eq⟩
    · exfalso
      let gen := bundleCyclicGen σ β
      have hpow_m : (β.1 ^ (q + 1)) ^ m = -1 := by
        have hexp : (q + 1) * m = (q - 1) * (q + 1) / 2 := by
          have h1 : 2 * ((q + 1) * m) = (q - 1) * (q + 1) := by
            calc 2 * ((q + 1) * m) = (2 * m) * (q + 1) := by ring
              _ = (q - 1) * (q + 1) := by rw [hm2]
          omega
        rw [← pow_mul, hexp]
        have hcardK : Nat.card K - 1 = (q + 1) * (q - 1) := by
          rw [hσ.natCard_eq_sq]
          change q ^ 2 - 1 = (q + 1) * (q - 1)
          have hq1 : 1 ≤ q := Nat.one_le_of_lt (by omega : 0 < q)
          have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega : 0 < q)
          zify [hq2_ge1, hq1]; ring
        have heven : Even (Nat.card K - 1) := ⟨m * (q + 1), by rw [hcardK, ← hm2]; ring⟩
        have h2 : (β.1 ^ ((Nat.card K - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel heven.two_dvd, ← Units.val_pow_eq_pow_val,
            hβ.pow_eq_one, Units.val_one]
        rcases sq_eq_one_iff.mp h2 with h1 | hm1
        · exfalso
          have hu1 : β ^ ((Nat.card K - 1) / 2) = 1 := Units.ext (by simpa using h1)
          have hdvd := hβ.dvd_of_pow_eq_one _ hu1
          have hpos : 0 < Nat.card K - 1 := by rw [hcardK]; exact Nat.mul_pos (by omega) hq_pos
          have hcard_ge2 : 2 ≤ Nat.card K - 1 := by rw [hcardK]; nlinarith
          exact absurd (Nat.le_of_dvd (Nat.div_pos hcard_ge2 (by decide)) hdvd)
            (not_le.mpr (Nat.div_lt_self hpos (by decide)))
        · have hdiv_eq : (Nat.card K - 1) / 2 = (q - 1) * (q + 1) / 2 := by
            rw [hcardK, mul_comm (q + 1) (q - 1)]
          rwa [← hdiv_eq]
      have hψ_fix : (gen ^ m).1.circleEquiv (γ.1.circleEquiv D) = γ.1.circleEquiv D := by
        rw [hγD_eq]
        apply Subtype.ext
        ext z
        cases z with
        | infty =>
          simp only [mem_circleEquiv_iff (gen ^ m).2]
          rw [(gen ^ m).1.pointEquiv.symm_apply_eq.mpr
            (bundleCyclicGen_pow_apply_infty σ β m).symm]
        | coe x =>
          have hx_neg : (gen ^ m).1.pointEquiv.symm ((x : K) : OnePoint K) =
              ((-x : K) : OnePoint K) := by
            apply (gen ^ m).1.pointEquiv.symm_apply_eq.mpr
            rw [bundleCyclicGen_pow_apply_coe, hpow_m, neg_one_mul, neg_neg]
          rw [mem_circleEquiv_iff (gen ^ m).2, hx_neg]
          simp only [coe_orrCircle, coe_mem_orrCircleSet_iff, map_zero, neg_zero,
            zero_mul, sub_zero, map_neg, neg_mul, mul_neg, neg_neg]
      let f : Fin (q - 1) → CircleGeometry.MiquelianCircle σ :=
        fun i ↦ (gen ^ i.1).1.circleEquiv (γ.1.circleEquiv D)
      have hnot_inj : ¬ Function.Injective f := by
        intro hinj
        have h0m : (⟨0, hq_pos⟩ : Fin (q - 1)) = ⟨m, by dsimp only [m]; omega⟩ := by
          apply hinj
          change (gen ^ 0).1.circleEquiv (γ.1.circleEquiv D) =
            (gen ^ m).1.circleEquiv (γ.1.circleEquiv D)
          rw [pow_zero]
          exact hψ_fix.symm
        have : (0 : ℕ) = m := congrArg Fin.val h0m
        dsimp only [m] at this
        omega
      have hcard_lt : (bundleOrbit σ β (γ.1.circleEquiv D)).ncard < q - 1 := by
        have himg : bundleOrbit σ β (γ.1.circleEquiv D) = (Finset.univ.image f : Set _) := by
          ext E
          simp only [bundleOrbit, f, gen, Set.mem_range, Finset.mem_coe, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩⟩
        rw [himg, Set.ncard_coe_finset]
        have hlt_univ : (Finset.univ.image f).card <
            (Finset.univ : Finset (Fin (q - 1))).card := by
          by_contra! hge
          have heq_card := le_antisymm Finset.card_image_le hge
          exact hnot_inj fun i j hij ↦
            Finset.card_image_iff.mp heq_card (Finset.mem_univ i) (Finset.mem_univ j) hij
        simpa using hlt_univ
      rw [bundleOrbit_affPGL_zero, Set.ncard_image_of_injective _ γ.1.circleEquiv.injective,
        hTNest.2] at hcard_lt
      have hq_eq : Nat.card ↥(CircleGeometry.miquelianSubfield σ) = q := rfl
      rw [hq_eq] at hcard_lt
      omega
  · rintro ⟨dU, b, hd, s, hs0, hs, hγD_eq⟩
    let γ := CircleGeometry.pglAut σ (CircleGeometry.affPGL dU 0)
    have h11b_nest := bundleOrbit_11b_isTNest hσ hodd hβ b hd s hs0 hs
    rw [← hγD_eq, bundleOrbit_affPGL_zero] at h11b_nest
    refine ⟨fun z ↦ ?_, ?_⟩
    · have hz' := h11b_nest.1 (γ.1.pointEquiv z)
      have hset_eq : { E ∈ γ.1.circleEquiv '' bundleOrbit σ β D | γ.1.pointEquiv z ∈ E.1 } =
          γ.1.circleEquiv '' { E ∈ bundleOrbit σ β D | z ∈ E.1 } := by
        ext E
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨⟨E₀, hE₀, rfl⟩, hzE⟩
          refine ⟨E₀, ⟨hE₀, ?_⟩, rfl⟩
          have hmem := (mem_circleEquiv_iff (CircleGeometry.pglAut_mem_autSubgroup σ _)
            E₀ (γ.1.pointEquiv z)).mp hzE
          rwa [γ.1.pointEquiv.symm_apply_apply] at hmem
        · rintro ⟨E₀, ⟨hE₀, hzE⟩, rfl⟩
          refine ⟨⟨E₀, hE₀, rfl⟩, ?_⟩
          apply (mem_circleEquiv_iff (CircleGeometry.pglAut_mem_autSubgroup σ _)
            E₀ (γ.1.pointEquiv z)).mpr
          rwa [γ.1.pointEquiv.symm_apply_apply]
      rw [hset_eq, Set.ncard_image_of_injective _ γ.1.circleEquiv.injective] at hz'
      exact hz'
    · have hc := h11b_nest.2
      rwa [Set.ncard_image_of_injective _ γ.1.circleEquiv.injective] at hc

/-- **Covered-point characterization of $D^H$**: for any circle $D$ purely secant to $B$, a point
$z \in M(q)$ lies in $\bigcup_{E \in D^H} E$ if and only if $z \notin \{0, \infty\}$ and $D$ is
secant ($|D \cap C| = 2$) to the unique bundle circle $C \in B$ passing through $0, \infty, z$. -/
theorem mem_nestPoints_bundleOrbit_iff [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {β : Kˣ} (hβ : IsPrimitiveRoot β (Nat.card K - 1))
    {D : CircleGeometry.MiquelianCircle σ} (hD : IsPurelySecantToBundle σ D)
    (z : OnePoint K) :
    z ∈ nestPoints σ (bundleOrbit σ β D) ↔
      ∃ (hz0 : z ≠ ((0 : K) : OnePoint K)) (hzinf : z ≠ ∞),
        (D.1 ∩ (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose.1).ncard = 2 := by
  have _ : Finite (OnePoint K) := (inferInstance : Finite (Option K))
  let gen := bundleCyclicGen σ β
  rw [mem_nestPoints_iff]
  constructor
  · rintro ⟨E, ⟨i, rfl⟩, hzE⟩
    have hz0 : z ≠ ((0 : K) : OnePoint K) := by
      rintro rfl
      have h0D : ((0 : K) : OnePoint K) ∈ D.1 := by
        have := (mem_circleEquiv_iff (gen ^ i.1).2 _ _).mp hzE
        rwa [(gen ^ i.1).1.pointEquiv.symm_apply_eq.mpr
          (bundleCyclicGen_pow_apply_zero σ β i.1).symm] at this
      exact hD.1 h0D
    have hzinf : z ≠ ∞ := by
      rintro rfl
      have hinfD : ∞ ∈ D.1 := by
        have := (mem_circleEquiv_iff (gen ^ i.1).2 _ _).mp hzE
        rwa [(gen ^ i.1).1.pointEquiv.symm_apply_eq.mpr
          (bundleCyclicGen_pow_apply_infty σ β i.1).symm] at this
      exact hD.2.1 hinfD
    refine ⟨hz0, hzinf, ?_⟩
    set C := (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose
    have hC_spec := (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose_spec.1
    have hC_mem : C ∈ zeroInftyBundle σ := hC_spec.1
    have hzC : z ∈ C.1 := hC_spec.2
    rcases hD.2.2 C hC_mem with h0 | h2
    · exfalso
      have hw : (gen ^ i.1).1.pointEquiv.symm z ∈ D.1 ∩ C.1 := by
        refine ⟨(mem_circleEquiv_iff (gen ^ i.1).2 _ _).mp hzE, ?_⟩
        have hzC' : z ∈ ((gen ^ i.1).1.circleEquiv C).1 := by
          rw [bundleCyclicGen_pow_fixes_bundle hσ hβ i.1 hC_mem]
          exact hzC
        exact (mem_circleEquiv_iff (gen ^ i.1).2 _ _).mp hzC'
      have hne : (D.1 ∩ C.1).Nonempty := ⟨_, hw⟩
      have hpos : 0 < (D.1 ∩ C.1).ncard := hne.ncard_pos
      omega
    · exact h2
  · rintro ⟨hz0, hzinf, hsec⟩
    set C := (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose
    have hC_spec := (existsUnique_zeroInftyBundle_mem hσ hz0 hzinf).choose_spec.1
    obtain ⟨p, hpD, hpC⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (D.1 ∩ C.1).ncard ≠ 0)
    have hp0 : p ≠ ((0 : K) : OnePoint K) := fun h ↦ hD.1 (h ▸ hpD)
    have hpinf : p ≠ ∞ := fun h ↦ hD.2.1 (h ▸ hpD)
    obtain ⟨i, hi⟩ :=
      bundleCyclicGen_transitive_on_bundle hσ hβ hC_spec.1 hpC hp0 hpinf hC_spec.2 hz0 hzinf
    refine ⟨(gen ^ i.1).1.circleEquiv D, ⟨i, rfl⟩, ?_⟩
    exact (mem_circleEquiv_iff (gen ^ i.1).2 D z).mpr (by
      rw [← hi, (gen ^ i.1).1.pointEquiv.symm_apply_apply]; exact hpD)

end BundleOrbits

end Papers.arxiv_2610_05514
