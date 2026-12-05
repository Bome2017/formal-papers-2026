module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The circle as a
   topological fractal", arXiv:2609.21611, https://arxiv.org/abs/2609.21611. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_21611.MetricAndCovering

/-!
# Arc-Partition Covering Number Inequality on Metric Circles

Formalization of Lemma 4.3 (`\label{lem:cut}`) of Benjamin Vejnar, *The circle as a topological
fractal* (`arXiv:2609.21611`), bounding the sum of covering numbers of a finite family of closed
arcs with pairwise disjoint interiors and connected union on a metric circle $(S, \rho)$.

## Main declarations
- `sum_coveringNumber_le_of_isClosedArc_partition`: if $\mathcal{P}$ is a finite family of closed
  arcs in $(S, \rho)$ with pairwise disjoint interiors and connected union, then
  $\sum_{I \in \mathcal{P}} N_\varepsilon(I) \le N_\varepsilon(\bigcup_{I \in \mathcal{P}} I) +
  2|\mathcal{P}|$ for every $\varepsilon > 0$ (`\label{lem:cut}`).

## Axioms
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex`:
  - `\label{lem:cut}`: `sum_coveringNumber_le_of_isClosedArc_partition`.
-/

public section

namespace Papers.arxiv_2609_21611

noncomputable section

open Set Filter

section CircleArcCoords

private lemma exists_circleIcc_of_isClosed_isConnected_ne_univ {D : Set UnitAddCircle}
    (hclosed : IsClosed D) (hconn : IsConnected D) (huniv : D ≠ Set.univ) :
    ∃ a b : ℝ, a ≤ b ∧ b - a < 1 ∧ D = Dynamics.circleIcc a b := by
  let e := unitAddCircleHomeomorphCircle
  have hD' : IsClosed (e '' D) := e.isClosed_image.mpr hclosed
  have hconn' : IsConnected (e '' D) := hconn.image e e.continuous.continuousOn
  have huniv' : e '' D ≠ Set.univ := by
    intro h
    apply huniv
    ext u
    refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
    obtain ⟨v, _, hvu⟩ := h.symm ▸ Set.mem_univ (e u)
    rwa [← e.injective hvu]
  obtain ⟨α, β, hαβ, hlen, heq⟩ :=
    TauCeti.exists_eq_circleExp_image_Icc hD' hconn'.isPreconnected hconn'.nonempty huniv'
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨α / (2 * Real.pi), β / (2 * Real.pi),
    div_le_div_of_nonneg_right hαβ h2pi.le, ?_, ?_⟩
  · rw [← sub_div, div_lt_one h2pi]
    exact hlen
  · ext u
    have hiff : u ∈ D ↔ e u ∈ e '' D :=
      ⟨fun hu ↦ ⟨u, hu, rfl⟩, by rintro ⟨v, _, hvu⟩; rwa [← e.injective hvu]⟩
    rw [hiff, heq, Dynamics.mem_circleIcc_iff]
    constructor
    · rintro ⟨θ, hθ, hθu⟩
      refine ⟨θ / (2 * Real.pi),
        ⟨div_le_div_of_nonneg_right hθ.1 h2pi.le, div_le_div_of_nonneg_right hθ.2 h2pi.le⟩, ?_⟩
      apply e.injective
      rw [unitAddCircleHomeomorphCircle_coe, mul_div_cancel₀ _ h2pi.ne', hθu]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨2 * Real.pi * t,
        ⟨(div_le_iff₀' h2pi).mp ht.1, (le_div_iff₀' h2pi).mp ht.2⟩, ?_⟩
      rw [unitAddCircleHomeomorphCircle_coe]

private lemma exists_strict_circleIcc_of_isClosedArc {I : Set UnitAddCircle}
    (hI : IsClosedArc UnitAddCircle I) :
    ∃ a b : ℝ, a < b ∧ b - a < 1 ∧ I = Dynamics.circleIcc a b := by
  have huniv : I ≠ Set.univ := by
    intro h
    obtain ⟨e⟩ := hI
    let p0 : UnitAddCircle := ((e.symm ⟨1 / 2, by norm_num, by norm_num⟩ : I) : UnitAddCircle)
    have hp0_end : p0 ∈ arcEndpoints I := by
      rw [h]
      refine ⟨Set.mem_univ p0, ?_⟩
      have hp0_eq : (p0 : UnitAddCircle) =
          (((AddCircle.equivIco (1 : ℝ) 0 p0 : ℝ)) : UnitAddCircle) := AddCircle.coe_equivIco.symm
      rw [hp0_eq, ← Set.compl_eq_univ_sdiff, ← Dynamics.circleIoo_eq_compl_singleton]
      exact ((convex_Ioo _ _).isConnected (Set.nonempty_Ioo.mpr (by linarith))).image _
        (AddCircle.continuous_mk' 1).continuousOn
    obtain ⟨heq_end, _⟩ := IsClosedArc.arcEndpoints_eq_pair e
    rw [heq_end] at hp0_end
    simp only [p0, Set.mem_insert_iff, Set.mem_singleton_iff] at hp0_end
    rcases hp0_end with h0 | h1
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 0 :=
        e.symm.injective (Subtype.ext h0)
      norm_num [Subtype.ext_iff] at this
    · have : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        e.symm.injective (Subtype.ext h1)
      norm_num [Subtype.ext_iff] at this
  obtain ⟨a, b, hab, hlen, heq⟩ :=
    exists_circleIcc_of_isClosed_isConnected_ne_univ hI.isClosed hI.isConnected huniv
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exfalso
    obtain ⟨x, y, hxy, hend⟩ := hI.exists_pair_ne_arcEndpoints
    have hxI : x ∈ I := (show x ∈ arcEndpoints I by simp [hend]).1
    have hyI : y ∈ I := (show y ∈ arcEndpoints I by simp [hend]).1
    rw [heq, Dynamics.mem_circleIcc_iff] at hxI hyI
    obtain ⟨tx, htx, rfl⟩ := hxI
    obtain ⟨ty, hty, rfl⟩ := hyI
    have htxa : tx = a := le_antisymm htx.2 htx.1
    have htya : ty = a := le_antisymm hty.2 hty.1
    exact hxy (congrArg ((↑) : ℝ → UnitAddCircle) (htxa.trans htya.symm))
  · exact ⟨a, b, hlt, hlen, heq⟩

private lemma unitAddCircle_coe_eq_coe_iff {x y : ℝ} :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩⟩

private lemma exists_neg_pos_circleIcc_of_zero_mem {D : Set UnitAddCircle}
    (hD : IsClosedArc UnitAddCircle D) (h0 : (0 : UnitAddCircle) ∈ D) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 ∧ D = Dynamics.circleIcc (-a) b := by
  obtain ⟨u, v, huv, hlen, heq⟩ := exists_strict_circleIcc_of_isClosedArc hD
  have h0' : (0 : UnitAddCircle) ∈ Dynamics.circleIcc u v := heq ▸ h0
  rw [Dynamics.mem_circleIcc_iff] at h0'
  obtain ⟨t, ht, ht0⟩ := h0'
  have ht0' : (t : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simpa using ht0
  obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_coe_iff.mp ht0'
  have htk : t = (k : ℝ) := by linarith
  subst htk
  refine ⟨-(u - (k : ℝ)), v - (k : ℝ), by linarith [ht.1], by linarith [ht.2],
    by linarith, ?_⟩
  rw [heq, neg_neg]
  have hshift : Dynamics.circleIcc (u - (k : ℝ)) (v - (k : ℝ)) =
      Dynamics.circleIcc ((u - (k : ℝ)) + (k : ℤ)) ((v - (k : ℝ)) + (k : ℤ)) :=
    (Dynamics.circleIcc_add_int (u - (k : ℝ)) (v - (k : ℝ)) k).symm
  simpa [sub_add_cancel] using hshift.symm

private lemma interval_pigeonhole_three {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) :
    (Set.Icc (-a₁) b₁ ⊆ Set.Icc (-a₂) b₂ ∪ Set.Icc (-a₃) b₃) ∨
    (Set.Icc (-a₂) b₂ ⊆ Set.Icc (-a₁) b₁ ∪ Set.Icc (-a₃) b₃) ∨
    (Set.Icc (-a₃) b₃ ⊆ Set.Icc (-a₁) b₁ ∪ Set.Icc (-a₂) b₂) := by
  have hsub : ∀ {a b a' b' a'' b'' : ℝ}, a ≤ a' → b ≤ b'' → 0 ≤ b' → 0 ≤ a'' →
      Set.Icc (-a) b ⊆ Set.Icc (-a') b' ∪ Set.Icc (-a'') b'' := by
    intro a b a' b' a'' b'' ha hb hb' ha'' x hx
    by_cases hx0 : x ≤ 0
    · left; exact ⟨by linarith [hx.1], by linarith⟩
    · push Not at hx0
      right; exact ⟨by linarith, by linarith [hx.2]⟩
  have h1 : (a₁ ≤ a₂ ∨ a₁ ≤ a₃) → (b₁ ≤ b₂ ∨ b₁ ≤ b₃) →
      Set.Icc (-a₁) b₁ ⊆ Set.Icc (-a₂) b₂ ∪ Set.Icc (-a₃) b₃ := by
    rintro (ha | ha) (hb | hb)
    · exact fun x hx ↦ Or.inl ((hsub ha hb hb₂ ha₂ hx).elim id id)
    · exact hsub ha hb hb₂ ha₃
    · exact Set.union_comm _ _ ▸ hsub ha hb hb₃ ha₂
    · exact fun x hx ↦ Or.inr ((hsub ha hb hb₃ ha₃ hx).elim id id)
  have h2 : (a₂ ≤ a₁ ∨ a₂ ≤ a₃) → (b₂ ≤ b₁ ∨ b₂ ≤ b₃) →
      Set.Icc (-a₂) b₂ ⊆ Set.Icc (-a₁) b₁ ∪ Set.Icc (-a₃) b₃ := by
    rintro (ha | ha) (hb | hb)
    · exact fun x hx ↦ Or.inl ((hsub ha hb hb₁ ha₁ hx).elim id id)
    · exact hsub ha hb hb₁ ha₃
    · exact Set.union_comm _ _ ▸ hsub ha hb hb₃ ha₁
    · exact fun x hx ↦ Or.inr ((hsub ha hb hb₃ ha₃ hx).elim id id)
  have h3 : (a₃ ≤ a₁ ∨ a₃ ≤ a₂) → (b₃ ≤ b₁ ∨ b₃ ≤ b₂) →
      Set.Icc (-a₃) b₃ ⊆ Set.Icc (-a₁) b₁ ∪ Set.Icc (-a₂) b₂ := by
    rintro (ha | ha) (hb | hb)
    · exact fun x hx ↦ Or.inl ((hsub ha hb hb₁ ha₁ hx).elim id id)
    · exact hsub ha hb hb₁ ha₂
    · exact Set.union_comm _ _ ▸ hsub ha hb hb₂ ha₁
    · exact fun x hx ↦ Or.inr ((hsub ha hb hb₂ ha₂ hx).elim id id)
  by_cases ha1 : a₁ ≤ a₂ ∨ a₁ ≤ a₃
  · by_cases hb1 : b₁ ≤ b₂ ∨ b₁ ≤ b₃
    · exact Or.inl (h1 ha1 hb1)
    · push Not at hb1
      by_cases ha23 : a₂ ≤ a₃
      · exact Or.inr (Or.inl (h2 (Or.inr ha23) (Or.inl hb1.1.le)))
      · push Not at ha23
        exact Or.inr (Or.inr (h3 (Or.inr ha23.le) (Or.inl hb1.2.le)))
  · push Not at ha1
    by_cases hb2 : b₂ ≤ b₁ ∨ b₂ ≤ b₃
    · exact Or.inr (Or.inl (h2 (Or.inl ha1.1.le) hb2))
    · push Not at hb2
      exact Or.inr (Or.inr (h3 (Or.inl ha1.2.le) (Or.inr hb2.2.le)))

private lemma card_filter_mem_le_two_of_optimal_closed_cover {S : Type*} [MetricSpace S]
    [CompactSpace S] (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) {M : Set S}
    {C : Finset (Set S)} (hcard : C.card = coveringNumber ε M)
    (hclosed : ∀ c ∈ C, IsClosed c) (hcov : IsEpsCover ε M C) (x : S) :
    (@Finset.filter _ (fun c ↦ x ∈ c) (Classical.decPred _) C).card ≤ 2 := by
  classical
  by_contra hgt
  have hthree : 2 < (C.filter (fun c ↦ x ∈ c)).card := by
    have hgt' : 2 < (@Finset.filter _ (fun c ↦ x ∈ c) (Classical.decPred _) C).card := by omega
    convert hgt'
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hthree
  simp only [Finset.mem_filter] at hc₁ hc₂ hc₃
  have hno_sub : ∀ {c c' : Set S}, c ∈ C → c' ∈ C → c ≠ c' → ¬ (c ⊆ c') := by
    intro c c' hc hc' hne hsub
    have hcov_erase : IsEpsCover ε M (C.erase c) := by
      refine ⟨fun d hd ↦ hcov.1 d (Finset.mem_of_mem_erase hd), fun y hy ↦ ?_⟩
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp (hcov.2 hy)
      by_cases hdc : d = c
      · subst hdc
        exact Set.mem_iUnion₂.mpr ⟨c', Finset.mem_erase.mpr ⟨hne.symm, hc'⟩, hsub hyd⟩
      · exact Set.mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩, hyd⟩
    have hle := coveringNumber_le_card e hε hcov_erase
    have hlt := Finset.card_erase_lt_of_mem hc
    omega
  have h_isArc : ∀ {c : Set S}, c ∈ C → x ∈ c → IsClosedArc S c := by
    intro c hc hxc
    have hcont : TopologicalSpace.IsContinuum c :=
      ⟨⟨x, hxc⟩, (hclosed c hc).isCompact, (hcov.1 c hc).1⟩
    rcases subcontinuum_trichotomy e hcont with hsub | harc | huniv
    · exfalso
      have hne : c ≠ (if c = c₁ then c₂ else c₁) := by
        split_ifs with h
        · exact h ▸ h12
        · exact h
      have hmem_other : (if c = c₁ then c₂ else c₁) ∈ C := by
        by_cases h : c = c₁ <;> simp [h, hc₁.1, hc₂.1]
      have hx_other : x ∈ (if c = c₁ then c₂ else c₁) := by
        by_cases h : c = c₁ <;> simp [h, hc₁.2, hc₂.2]
      have hsub' : c ⊆ (if c = c₁ then c₂ else c₁) := fun y hy ↦ by
        have hyx : y = x := hsub hy hxc
        rwa [hyx]
      exact hno_sub hc hmem_other hne hsub'
    · exact harc
    · exfalso
      have hne : (if c = c₁ then c₂ else c₁) ≠ c := by
        split_ifs with h
        · exact h ▸ h12.symm
        · exact Ne.symm h
      have hmem_other : (if c = c₁ then c₂ else c₁) ∈ C := by
        by_cases h : c = c₁ <;> simp [h, hc₁.1, hc₂.1]
      have hsub' : (if c = c₁ then c₂ else c₁) ⊆ c := huniv.symm ▸ Set.subset_univ _
      exact hno_sub hmem_other hc hne hsub'
  let e₀ : S ≃ₜ UnitAddCircle :=
    (e.trans unitAddCircleHomeomorphCircle.symm).trans
      (Homeomorph.addRight (-(e.trans unitAddCircleHomeomorphCircle.symm x)))
  have he₀_x : e₀ x = 0 := by simp [e₀]
  have harc1 := (h_isArc hc₁.1 hc₁.2).image_homeomorph e₀
  have harc2 := (h_isArc hc₂.1 hc₂.2).image_homeomorph e₀
  have harc3 := (h_isArc hc₃.1 hc₃.2).image_homeomorph e₀
  obtain ⟨a₁, b₁, ha₁0, hb₁0, _, heq1⟩ :=
    exists_neg_pos_circleIcc_of_zero_mem harc1 ⟨x, hc₁.2, he₀_x⟩
  obtain ⟨a₂, b₂, ha₂0, hb₂0, _, heq2⟩ :=
    exists_neg_pos_circleIcc_of_zero_mem harc2 ⟨x, hc₂.2, he₀_x⟩
  obtain ⟨a₃, b₃, ha₃0, hb₃0, _, heq3⟩ :=
    exists_neg_pos_circleIcc_of_zero_mem harc3 ⟨x, hc₃.2, he₀_x⟩
  have hlift_sub : ∀ {c c' c'' : Set S} {a b a' b' a'' b'' : ℝ},
      e₀ '' c = Dynamics.circleIcc (-a) b →
      e₀ '' c' = Dynamics.circleIcc (-a') b' →
      e₀ '' c'' = Dynamics.circleIcc (-a'') b'' →
      Set.Icc (-a) b ⊆ Set.Icc (-a') b' ∪ Set.Icc (-a'') b'' →
      c ⊆ c' ∪ c'' := by
    intro c c' c'' a b a' b' a'' b'' h1 h2 h3 hsub y hy
    have hy0 : e₀ y ∈ Dynamics.circleIcc (-a) b := h1 ▸ ⟨y, hy, rfl⟩
    rw [Dynamics.mem_circleIcc_iff] at hy0
    obtain ⟨t, ht, hty⟩ := hy0
    rcases hsub ht with ht' | ht''
    · left
      have : e₀ y ∈ e₀ '' c' := h2.symm ▸ ⟨t, ht', hty⟩
      obtain ⟨z, hz, hzy⟩ := this
      rwa [← e₀.injective hzy]
    · right
      have : e₀ y ∈ e₀ '' c'' := h3.symm ▸ ⟨t, ht'', hty⟩
      obtain ⟨z, hz, hzy⟩ := this
      rwa [← e₀.injective hzy]
  rcases interval_pigeonhole_three ha₁0 hb₁0 ha₂0 hb₂0 ha₃0 hb₃0 with hsub1 | hsub2 | hsub3
  · have hsub := hlift_sub heq1 heq2 heq3 hsub1
    have hcov_erase : IsEpsCover ε M (C.erase c₁) := by
      refine ⟨fun d hd ↦ hcov.1 d (Finset.mem_of_mem_erase hd), fun y hy ↦ ?_⟩
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp (hcov.2 hy)
      by_cases hdc : d = c₁
      · subst hdc
        rcases hsub hyd with hy2 | hy3
        · exact Set.mem_iUnion₂.mpr ⟨c₂, Finset.mem_erase.mpr ⟨h12.symm, hc₂.1⟩, hy2⟩
        · exact Set.mem_iUnion₂.mpr ⟨c₃, Finset.mem_erase.mpr ⟨h13.symm, hc₃.1⟩, hy3⟩
      · exact Set.mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩, hyd⟩
    have hle := coveringNumber_le_card e hε hcov_erase
    have hlt := Finset.card_erase_lt_of_mem hc₁.1
    omega
  · have hsub := hlift_sub heq2 heq1 heq3 hsub2
    have hcov_erase : IsEpsCover ε M (C.erase c₂) := by
      refine ⟨fun d hd ↦ hcov.1 d (Finset.mem_of_mem_erase hd), fun y hy ↦ ?_⟩
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp (hcov.2 hy)
      by_cases hdc : d = c₂
      · subst hdc
        rcases hsub hyd with hy1 | hy3
        · exact Set.mem_iUnion₂.mpr ⟨c₁, Finset.mem_erase.mpr ⟨h12, hc₁.1⟩, hy1⟩
        · exact Set.mem_iUnion₂.mpr ⟨c₃, Finset.mem_erase.mpr ⟨h23.symm, hc₃.1⟩, hy3⟩
      · exact Set.mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩, hyd⟩
    have hle := coveringNumber_le_card e hε hcov_erase
    have hlt := Finset.card_erase_lt_of_mem hc₂.1
    omega
  · have hsub := hlift_sub heq3 heq1 heq2 hsub3
    have hcov_erase : IsEpsCover ε M (C.erase c₃) := by
      refine ⟨fun d hd ↦ hcov.1 d (Finset.mem_of_mem_erase hd), fun y hy ↦ ?_⟩
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp (hcov.2 hy)
      by_cases hdc : d = c₃
      · subst hdc
        rcases hsub hyd with hy1 | hy2
        · exact Set.mem_iUnion₂.mpr ⟨c₁, Finset.mem_erase.mpr ⟨h13, hc₁.1⟩, hy1⟩
        · exact Set.mem_iUnion₂.mpr ⟨c₂, Finset.mem_erase.mpr ⟨h23, hc₂.1⟩, hy2⟩
      · exact Set.mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩, hyd⟩
    have hle := coveringNumber_le_card e hε hcov_erase
    have hlt := Finset.card_erase_lt_of_mem hc₃.1
    omega

private lemma orientation_entry_bound_unitAddCircle (P : Finset (Set UnitAddCircle))
    (harc : ∀ I ∈ P, IsClosedArc UnitAddCircle I)
    (hdisj : (P : Set (Set UnitAddCircle)).PairwiseDisjoint interior) :
    ∃ init : Set UnitAddCircle → UnitAddCircle,
      (∀ I ∈ P, init I ∈ I) ∧
      ∀ {D : Set UnitAddCircle}, IsClosed D → IsConnected D →
        (@Finset.filter _ (fun I ↦ (D ∩ I).Nonempty) (Classical.decPred _) P).card ≤
          1 + (@Finset.filter _ (fun I ↦ init I ∈ D) (Classical.decPred _) P).card := by
  classical
  choose α β hαβ hlen heq using fun (I : {I // I ∈ P}) ↦
    exists_strict_circleIcc_of_isClosedArc (harc I.1 I.2)
  have heq_I : ∀ {I : Set UnitAddCircle} (hI : I ∈ P),
      I = Dynamics.circleIcc (α ⟨I, hI⟩) (β ⟨I, hI⟩) := fun hI ↦ heq ⟨_, hI⟩
  let init : Set UnitAddCircle → UnitAddCircle := fun I ↦
    if h : I ∈ P then ((α ⟨I, h⟩ : ℝ) : UnitAddCircle) else 0
  refine ⟨init, ?_, ?_⟩
  · intro I hI
    simp only [init, dite_eq_left hI]
    suffices ((α ⟨I, hI⟩ : ℝ) : UnitAddCircle) ∈ Dynamics.circleIcc (α ⟨I, hI⟩) (β ⟨I, hI⟩) by
      simpa [← heq_I hI] using this
    rw [Dynamics.mem_circleIcc_iff]
    exact ⟨α ⟨I, hI⟩, Set.left_mem_Icc.mpr (hαβ ⟨I, hI⟩).le, rfl⟩
  · intro D hD_closed hD_conn
    by_cases hD_univ : D = Set.univ
    · subst hD_univ
      simp only [Set.univ_inter, Set.mem_univ, Finset.filter_true]
      exact (Finset.card_filter_le _ _).trans (Nat.le_add_left _ _)
    · obtain ⟨u, v, huv, hvlen, hDeq⟩ :=
        exists_circleIcc_of_isClosed_isConnected_ne_univ hD_closed hD_conn hD_univ
      let P_meet := P.filter (fun I ↦ (D ∩ I).Nonempty)
      let P_init := P.filter (fun I ↦ init I ∈ D)
      let P_enter := P.filter (fun I ↦ (D ∩ I).Nonempty ∧ init I ∉ D)
      have hsub_union : P_meet ⊆ P_init ∪ P_enter := by
        intro I hI
        simp only [P_meet, Finset.mem_filter] at hI
        by_cases hinit : init I ∈ D
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI.1, hinit⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI.1, hI.2, hinit⟩)
      have h_enter_le_one : P_enter.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro I₁ hI₁ I₂ hI₂
        simp only [P_enter, Finset.mem_filter] at hI₁ hI₂
        have h_witness : ∀ {I : Set UnitAddCircle} (hIP : I ∈ P),
            (D ∩ I).Nonempty → init I ∉ D →
            ∃ k : ℤ, α ⟨I, hIP⟩ < u + (k : ℝ) + 1 ∧ u + (k : ℝ) + 1 ≤ β ⟨I, hIP⟩ := by
          intro I hIP hmeet hnotinit
          let a := α ⟨I, hIP⟩
          let b := β ⟨I, hIP⟩
          let k : ℤ := Int.floor (a - u)
          have hk_le : (k : ℝ) ≤ a - u := Int.floor_le (a - u)
          have hk_lt : a - u < (k : ℝ) + 1 := Int.lt_floor_add_one (a - u)
          have hnotinit' :
              (a : UnitAddCircle) ∉ Dynamics.circleIcc (u + (k : ℝ)) (v + (k : ℝ)) := by
            have hshift : Dynamics.circleIcc (u + (k : ℝ)) (v + (k : ℝ)) = D := by
              rw [hDeq]; exact Dynamics.circleIcc_add_int u v k
            rw [hshift]
            simpa [init, dite_eq_left hIP, a] using hnotinit
          have hva : v + (k : ℝ) < a := by
            by_contra hle
            push Not at hle
            exact hnotinit' ⟨a, ⟨by linarith, hle⟩, rfl⟩
          obtain ⟨z, hzD, hzI⟩ := hmeet
          rw [← Dynamics.circleIcc_add_int u v k] at hDeq
          rw [hDeq, Dynamics.mem_circleIcc_iff] at hzD
          rw [heq_I hIP, Dynamics.mem_circleIcc_iff] at hzI
          obtain ⟨s, hs, hsz⟩ := hzD
          obtain ⟨t, ht, htz⟩ := hzI
          obtain ⟨m, hm⟩ := unitAddCircle_coe_eq_coe_iff.mp (htz.trans hsz.symm)
          have hts : t - s = (m : ℝ) := hm
          have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith [hs.2, ht.1]
          have hm_lt : (m : ℝ) < 2 := by
            have h1 : b < a + 1 := by linarith [hlen ⟨I, hIP⟩]
            have h2 : a < u + (k : ℝ) + 1 := by linarith
            linarith [hs.1, ht.2]
          have hm1 : m = 1 := by
            have hm0 : 0 < m := by exact_mod_cast hm_gt
            have hm2 : m < 2 := by exact_mod_cast hm_lt
            omega
          subst hm1
          refine ⟨k, by linarith, ?_⟩
          norm_num at hts
          linarith [hs.1, ht.2]
        obtain ⟨k₁, hlo₁, hhi₁⟩ := h_witness hI₁.1 hI₁.2.1 hI₁.2.2
        obtain ⟨k₂, hlo₂, hhi₂⟩ := h_witness hI₂.1 hI₂.2.1 hI₂.2.2
        let δ : ℝ := min (u + (k₁ : ℝ) + 1 - α ⟨I₁, hI₁.1⟩) (u + (k₂ : ℝ) + 1 - α ⟨I₂, hI₂.1⟩) / 2
        have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.mpr hlo₁) (sub_pos.mpr hlo₂))
        have hδ₁ : δ ≤ (u + (k₁ : ℝ) + 1 - α ⟨I₁, hI₁.1⟩) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hδ₂ : δ ≤ (u + (k₂ : ℝ) + 1 - α ⟨I₂, hI₂.1⟩) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        let w : UnitAddCircle := ((u + 1 - δ : ℝ) : UnitAddCircle)
        have hw₁ : w ∈ interior I₁ := by
          rw [heq_I hI₁.1, Dynamics.interior_circleIcc_eq_circleIoo (hlen ⟨I₁, hI₁.1⟩),
            Dynamics.mem_circleIoo_iff]
          refine ⟨u + (k₁ : ℝ) + 1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
          have heq_shift : (u + 1 - δ) + (k₁ : ℤ) = u + (k₁ : ℝ) + 1 - δ := by ring
          rw [← heq_shift]
          exact UnitAddCircle.coe_add_int (u + 1 - δ) k₁
        have hw₂ : w ∈ interior I₂ := by
          rw [heq_I hI₂.1, Dynamics.interior_circleIcc_eq_circleIoo (hlen ⟨I₂, hI₂.1⟩),
            Dynamics.mem_circleIoo_iff]
          refine ⟨u + (k₂ : ℝ) + 1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
          have heq_shift : (u + 1 - δ) + (k₂ : ℤ) = u + (k₂ : ℝ) + 1 - δ := by ring
          rw [← heq_shift]
          exact UnitAddCircle.coe_add_int (u + 1 - δ) k₂
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hI₁.1 hI₂.1 hne) hw₁ hw₂
      have h_bound : P_meet.card ≤ 1 + P_init.card :=
        calc P_meet.card ≤ (P_init ∪ P_enter).card := Finset.card_le_card hsub_union
          _ ≤ P_init.card + P_enter.card := Finset.card_union_le P_init P_enter
          _ ≤ P_init.card + 1 := Nat.add_le_add_left h_enter_le_one _
          _ = 1 + P_init.card := Nat.add_comm _ _
      convert h_bound

/-- **Lemma 4.3 (`\label{lem:cut}`)**: Let $\mathcal{P}$ be a finite family of closed arcs in a
metric circle $(S, \rho)$ with pairwise disjoint interiors such that
$\bigcup_{I \in \mathcal{P}} I$ is connected. Then
$$\sum_{I \in \mathcal{P}} N_\varepsilon(I) \le
N_\varepsilon\Bigl(\bigcup_{I \in \mathcal{P}} I\Bigr) + 2|\mathcal{P}|$$
for every $\varepsilon > 0$. -/
theorem sum_coveringNumber_le_of_isClosedArc_partition {S : Type*} [MetricSpace S] [CompactSpace S]
    (e : S ≃ₜ Circle) {ε : ℝ} (hε : 0 < ε) (P : Finset (Set S))
    (harc : ∀ I ∈ P, IsClosedArc S I)
    (hdisj : (P : Set (Set S)).PairwiseDisjoint interior)
    (_hconn : IsConnected (⋃ I ∈ P, I)) :
    ∑ I ∈ P, coveringNumber ε I ≤ coveringNumber ε (⋃ I ∈ P, I) + 2 * P.card := by
  classical
  let M : Set S := ⋃ I ∈ P, I
  obtain ⟨C, hcard, hclosed, hcov⟩ := exists_closed_isEpsCover_card_eq_coveringNumber e hε M
  let e' : S ≃ₜ UnitAddCircle := e.trans unitAddCircleHomeomorphCircle.symm
  let imgF : Set S → Set UnitAddCircle := Set.image e'
  have himgF_inj : Function.Injective imgF := by
    intro A B hab
    dsimp [imgF] at hab
    ext x
    have : e' x ∈ e' '' A ↔ e' x ∈ e' '' B := by rw [hab]
    simpa [e'.injective.mem_set_image] using this
  let P' : Finset (Set UnitAddCircle) := P.image imgF
  have hP'_card : P'.card = P.card := Finset.card_image_of_injective P himgF_inj
  have harc' : ∀ I' ∈ P', IsClosedArc UnitAddCircle I' := by
    intro I' hI'
    obtain ⟨I, hIP, rfl⟩ := Finset.mem_image.mp hI'
    exact (harc I hIP).image_homeomorph e'
  have hdisj' : (P' : Set (Set UnitAddCircle)).PairwiseDisjoint interior := by
    intro I₁' hI₁' I₂' hI₂' hne
    obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp hI₁'
    obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp hI₂'
    have hI12 : I₁ ≠ I₂ := fun h ↦ hne (congrArg imgF h)
    have hint1 : interior (e' '' I₁) = e' '' interior I₁ := (e'.image_interior I₁).symm
    have hint2 : interior (e' '' I₂) = e' '' interior I₂ := (e'.image_interior I₂).symm
    dsimp [Function.onFun, imgF]
    rw [hint1, hint2, Set.disjoint_image_iff e'.injective]
    exact hdisj hI₁ hI₂ hI12
  obtain ⟨init', hinit'_mem, horient⟩ := orientation_entry_bound_unitAddCircle P' harc' hdisj'
  let aPt : Set S → S := fun I ↦ e'.symm (init' (e' '' I))
  have haPt_mem : ∀ I ∈ P, aPt I ∈ I := by
    intro I hIP
    have hm : init' (e' '' I) ∈ e' '' I :=
      hinit'_mem (e' '' I) (Finset.mem_image_of_mem imgF hIP)
    obtain ⟨x, hx, hxe⟩ := hm
    have : aPt I = x := by
      dsimp [aPt]
      rw [← hxe, e'.symm_apply_apply]
    rwa [this]
  have h_each_I : ∀ I ∈ P,
      coveringNumber ε I ≤ (C.filter (fun c ↦ (c ∩ I).Nonempty)).card := by
    intro I hIP
    refine coveringNumber_le_card e hε ⟨fun c hc ↦ hcov.1 c (Finset.mem_of_mem_filter c hc), ?_⟩
    intro x hxI
    have hxM : x ∈ M := Set.mem_iUnion₂.mpr ⟨I, hIP, hxI⟩
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hcov.2 hxM)
    exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, ⟨x, hxc, hxI⟩⟩, hxc⟩
  have h_each_C : ∀ c ∈ C,
      (P.filter (fun I ↦ (c ∩ I).Nonempty)).card ≤
        1 + (P.filter (fun I ↦ aPt I ∈ c)).card := by
    intro c hcC
    let D : Set UnitAddCircle := e' '' c
    have hD_closed : IsClosed D := e'.isClosed_image.mpr (hclosed c hcC)
    have hD_conn : IsConnected D := (hcov.1 c hcC).1.image e' e'.continuous.continuousOn
    have hmap1 : (P.filter (fun I ↦ (c ∩ I).Nonempty)).image imgF =
        P'.filter (fun I' ↦ (D ∩ I').Nonempty) := by
      ext I'
      simp only [P', D, imgF, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨I, ⟨hIP, z, hzc, hzI⟩, rfl⟩
        exact ⟨⟨I, hIP, rfl⟩, ⟨e' z, ⟨z, hzc, rfl⟩, ⟨z, hzI, rfl⟩⟩⟩
      · rintro ⟨⟨I, hIP, rfl⟩, ⟨w, ⟨z₁, hz₁c, rfl⟩, ⟨z₂, hz₂I, hw2⟩⟩⟩
        have hz12 : z₁ = z₂ := (e'.injective hw2).symm
        subst hz12
        exact ⟨I, ⟨hIP, ⟨z₁, hz₁c, hz₂I⟩⟩, rfl⟩
    have hmap2 : (P.filter (fun I ↦ aPt I ∈ c)).image imgF =
        P'.filter (fun I' ↦ init' I' ∈ D) := by
      ext I'
      simp only [P', D, aPt, imgF, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨I, ⟨hIP, hmem⟩, rfl⟩
        refine ⟨⟨I, hIP, rfl⟩, ⟨e'.symm (init' (e' '' I)), hmem, ?_⟩⟩
        exact e'.apply_symm_apply _
      · rintro ⟨⟨I, hIP, rfl⟩, ⟨z, hzc, hze⟩⟩
        refine ⟨I, ⟨hIP, ?_⟩, rfl⟩
        have : e'.symm (init' (e' '' I)) = z := by
          rw [← hze, e'.symm_apply_apply]
        rwa [this]
    rw [← Finset.card_image_of_injective _ himgF_inj, hmap1,
      ← Finset.card_image_of_injective _ himgF_inj, hmap2]
    convert horient hD_closed hD_conn
  have h_double1 :
      ∑ I ∈ P, (C.filter (fun c ↦ (c ∩ I).Nonempty)).card =
        ∑ c ∈ C, (P.filter (fun I ↦ (c ∩ I).Nonempty)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h_double2 :
      ∑ c ∈ C, (P.filter (fun I ↦ aPt I ∈ c)).card =
        ∑ I ∈ P, (C.filter (fun c ↦ aPt I ∈ c)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h_mult : ∀ I ∈ P, (C.filter (fun c ↦ aPt I ∈ c)).card ≤ 2 := by
    intro I hIP
    have haM : aPt I ∈ M := Set.mem_iUnion₂.mpr ⟨I, hIP, haPt_mem I hIP⟩
    convert card_filter_mem_le_two_of_optimal_closed_cover e hε hcard hclosed hcov (aPt I)
  calc ∑ I ∈ P, coveringNumber ε I
      ≤ ∑ I ∈ P, (C.filter (fun c ↦ (c ∩ I).Nonempty)).card := Finset.sum_le_sum h_each_I
    _ = ∑ c ∈ C, (P.filter (fun I ↦ (c ∩ I).Nonempty)).card := h_double1
    _ ≤ ∑ c ∈ C, (1 + (P.filter (fun I ↦ aPt I ∈ c)).card) := Finset.sum_le_sum h_each_C
    _ = C.card + ∑ c ∈ C, (P.filter (fun I ↦ aPt I ∈ c)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ = C.card + ∑ I ∈ P, (C.filter (fun c ↦ aPt I ∈ c)).card := by rw [h_double2]
    _ ≤ C.card + ∑ _I ∈ P, 2 := Nat.add_le_add_left (Finset.sum_le_sum h_mult) _
    _ = coveringNumber ε M + 2 * P.card := by
          rw [hcard, Finset.sum_const, smul_eq_mul, mul_comm]

end CircleArcCoords

end

end Papers.arxiv_2609_21611
