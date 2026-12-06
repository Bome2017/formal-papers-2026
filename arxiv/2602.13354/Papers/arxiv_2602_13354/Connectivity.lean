module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Wenhua Zhao, "An affirmative
   answer to a question on connectivity of p-subgroup posets with irreducible characters",
   arXiv:2602.13354v1, https://arxiv.org/abs/2602.13354. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13354.ChainConnectivity
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

/-!
# Connected Components and Main Bounds for $\Gamma_{p,e}(G)$ (Lemma 2.1 and Theorem 2.3)

This module proves Lemma 2.1 and Theorem 2.3 of `arXiv:2602.13354v1`:

* **Lemma 2.1 (`An_affirmative_answer.tex:263-268`, `piZero_eq_range_of_le_card`)**: for a
  finite $p$-group $G$ and any subgroup $H \le G$ with $|H| \ge p^{e+1}$,
  $$\pi_0(\Gamma_{p,e}(G)) = \{[(H, \varphi)] \mid \varphi \in \mathrm{Irr}(H)\}.$$
* **Theorem 2.3 (`An_affirmative_answer.tex:349-356`,
  `card_inf_center_le_card_piZero_le_card_irr` and
  `posetIsConnected_iff_intersectionOrderSucc_eq_bot`)**: for a finite $p$-group $G$ with
  $p^{e+1} \mid |G|$ and $I = \bigcap_{|H| = p^{e+1}} H$,
  $$|I \cap Z(G)| \le |\pi_0(\Gamma_{p,e}(G))| \le |\mathrm{Irr}(I)|,$$
  and $\Gamma_{p,e}(G)$ is connected if and only if $I = 1$.

## Source correspondence

* Lemma 2.1 (citing Meng–Yang, Lemma 4) and Theorem 2.3 in `An_affirmative_answer.tex`
  (Section 2, lines 263–268 and 349–407).
-/

public section

namespace Papers.arxiv_2602_13354

open TauCeti

universe u

section QuotientHelpers

variable {G : Type u} [Group G] [Finite G]

/-- Card bound for the join of two commuting cyclic subgroups of prime order `p`. -/
private theorem card_sup_zpowers_dvd_sq {Q : Type*} [Group Q]
    {p : ℕ} (hp : p.Prime) {x y : Q} (hx : orderOf x = p) (hy : orderOf y = p)
    (hcomm : Commute x y) :
    Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers y) ∣ p ^ 2 := by
  have _ : Fact p.Prime := ⟨hp⟩
  let C₁ := Subgroup.zpowers x
  let C₂ := Subgroup.zpowers y
  have hC₁ : Nat.card C₁ = p := by rw [Nat.card_zpowers, hx]
  have hC₂ : Nat.card C₂ = p := by rw [Nat.card_zpowers, hy]
  have hcomm_sub : ∀ a ∈ C₁, ∀ b ∈ C₂, Commute a b := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (hcomm.zpow_left i).zpow_right j
  let f : ↥C₁ × ↥C₂ →* ↥(C₁ ⊔ C₂) :=
    { toFun := fun ab ↦
        ⟨(ab.1 : Q) * (ab.2 : Q),
          (C₁ ⊔ C₂).mul_mem (Subgroup.mem_sup_left ab.1.2) (Subgroup.mem_sup_right ab.2.2)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun ab₁ ab₂ ↦ by
        ext
        change ((ab₁.1 : Q) * (ab₂.1 : Q)) * ((ab₁.2 : Q) * (ab₂.2 : Q)) =
          ((ab₁.1 : Q) * (ab₁.2 : Q)) * ((ab₂.1 : Q) * (ab₂.2 : Q))
        have hc := (hcomm_sub ab₂.1 ab₂.1.2 ab₁.2 ab₁.2.2).eq
        calc ((ab₁.1 : Q) * (ab₂.1 : Q)) * ((ab₁.2 : Q) * (ab₂.2 : Q))
            = (ab₁.1 : Q) * ((ab₂.1 : Q) * (ab₁.2 : Q)) * (ab₂.2 : Q) := by group
          _ = (ab₁.1 : Q) * ((ab₁.2 : Q) * (ab₂.1 : Q)) * (ab₂.2 : Q) := by rw [hc]
          _ = ((ab₁.1 : Q) * (ab₁.2 : Q)) * ((ab₂.1 : Q) * (ab₂.2 : Q)) := by group }
  have hf_surj : Function.Surjective f := by
    intro z
    have hz : (z : Q) ∈ Subgroup.closure ((C₁ : Set Q) ∪ C₂) :=
      Subgroup.sup_eq_closure C₁ C₂ ▸ z.2
    refine Subgroup.closure_induction
      (p := fun g hg ↦ ∃ ab, f ab = ⟨g, Subgroup.sup_eq_closure C₁ C₂ ▸ hg⟩)
      (fun g hg ↦ ?_) ⟨(1, 1), Subtype.ext (mul_one 1)⟩
      (fun u v _ _ ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ↦ ⟨(a₁ * a₂, b₁ * b₂), by
        change f ((a₁, b₁) * (a₂, b₂)) = ⟨u * v, _⟩
        rw [map_mul, h₁, h₂]; rfl⟩)
      (fun u _ ⟨⟨a, b⟩, h⟩ ↦ ⟨(a⁻¹, b⁻¹), by
        change f ((a, b)⁻¹) = ⟨u⁻¹, _⟩
        rw [map_inv, h]; rfl⟩) hz
    rcases hg with hg1 | hg2
    · exact ⟨(⟨g, hg1⟩, 1), Subtype.ext (mul_one g)⟩
    · exact ⟨(1, ⟨g, hg2⟩), Subtype.ext (one_mul g)⟩
  have hrange : f.range = ⊤ := MonoidHom.range_eq_top.mpr hf_surj
  have hdvd : Nat.card f.range ∣ Nat.card (↥C₁ × ↥C₂) := Subgroup.card_range_dvd f
  rw [hrange, Subgroup.card_top, Nat.card_prod, hC₁, hC₂, ← sq] at hdvd
  exact hdvd

omit [Finite G] in
/-- Preimage of a subgroup `W ≤ N ⧸ D.subgroupOf N` in `G` has cardinality
`Nat.card D * Nat.card W`. -/
private theorem card_comap_mk_map_subtype {D N : Subgroup G} (hDN : D ≤ N)
    [(D.subgroupOf N).Normal] (W : Subgroup (N ⧸ D.subgroupOf N)) :
    Nat.card ↥((W.comap (QuotientGroup.mk' (D.subgroupOf N))).map N.subtype) =
      Nat.card D * Nat.card W := by
  let π := QuotientGroup.mk' (D.subgroupOf N)
  let L₀ : Subgroup N := W.comap π
  have hker : D.subgroupOf N ≤ L₀ := by
    intro x hx
    change π x ∈ W
    have hx1 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hx1]
    exact W.one_mem
  let φ : L₀ →* W :=
    { toFun := fun x ↦ ⟨π x.1, x.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
  have hφ_surj : Function.Surjective φ := by
    intro ⟨w, hwW⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective (D.subgroupOf N) w
    exact ⟨⟨n, hwW⟩, rfl⟩
  have hker_eq : φ.ker = (D.subgroupOf N).subgroupOf L₀ := by
    ext x
    simp [φ, π, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
      QuotientGroup.eq_one_iff]
  let _ : φ.ker.Normal := MonoidHom.normal_ker φ
  have hq_equiv : (L₀ ⧸ φ.ker) ≃* W :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hker_card : Nat.card φ.ker = Nat.card D := by
    rw [hker_eq]
    have heqv : ↥((D.subgroupOf N).subgroupOf L₀) ≃* ↥D :=
      { toFun := fun x ↦ ⟨x.1.1.1, x.2⟩
        invFun := fun d ↦ ⟨⟨⟨d.1, hDN d.2⟩, hker d.2⟩, d.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact Nat.card_congr heqv.toEquiv
  have hmap_card : Nat.card ↥(L₀.map N.subtype) = Nat.card L₀ :=
    Nat.card_congr (L₀.equivMapOfInjective N.subtype N.subtype_injective).toEquiv.symm
  rw [hmap_card, hlag, Nat.card_congr hq_equiv.toEquiv, hker_card, mul_comm]

/-- A nontrivial finite $p$-group contains an element of order $p$. -/
private lemma exists_orderOf_eq_prime_of_isPGroup {p : ℕ} (hp : p.Prime)
    {H : Type*} [Group H] [Finite H] (hH : IsPGroup p H) [Nontrivial H] :
    ∃ g : H, orderOf g = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hH.exists_card_eq
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk
    exact not_subsingleton H (Finite.card_le_one_iff_subsingleton.mp hk.le)
  have hdvd : p ∣ Nat.card H := by
    rw [hk]
    exact dvd_pow_self p hk_ne0
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hdvd
  exact exists_prime_orderOf_dvd_card p hdvd

/-- A strict subgroup of a finite group has strictly smaller cardinality. -/
private lemma subgroup_card_lt_of_lt {H K : Subgroup G} (hHK : H < K) :
    Nat.card H < Nat.card K :=
  Nat.lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hHK.le))
    fun heq ↦ hHK.ne (Subgroup.eq_of_le_of_card_ge hHK.le heq.ge)

end QuotientHelpers

section MainResults

variable {p e : ℕ} {G : Type u} [Group G] [Finite G]

/-- Helper for Lemma 2.1: in a finite $p$-group `G`, any two subgroups `K H : Subgroup G` of
order `p ^ (e + 1)` have the property that every `ψ ∈ Irr(K)` is connected in `Γ_{p,e}(G)` to
some `φ ∈ Irr(H)`. -/
private theorem exists_irr_connectedInPoset_of_card_eq_pow_succ
    (hp : p.Prime) (hG : IsPGroup p G)
    {K H : Subgroup G} (hK_card : Nat.card K = p ^ (e + 1)) (hH_card : Nat.card H = p ^ (e + 1))
    {ψ : ↥K → ℂ} (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ ↥K) :
    ∃ (φ : ↥H → ℂ) (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ ↥H),
      ConnectedInPoset
        ⟨K, ψ, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup K,
          hK_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hψ⟩
        ⟨H, φ, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup H,
          hH_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hφ⟩ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hG_nilp : Group.IsNilpotent G := hG.isNilpotent
  have hstep_same_M : ∀ (K₁ L₁ M : Subgroup G)
      (hK₁ : Nat.card K₁ = p ^ (e + 1)) (hL₁ : Nat.card L₁ = p ^ (e + 1))
      (hM : Nat.card M = p ^ (e + 2)) (hK₁M : K₁ ≤ M) (hL₁M : L₁ ≤ M)
      {ψ₁ : ↥K₁ → ℂ} (hψ₁ : ψ₁ ∈ TauCeti.irreducibleCharacters ℂ ↥K₁),
      ∃ (η₁ : ↥L₁ → ℂ) (hη₁ : η₁ ∈ TauCeti.irreducibleCharacters ℂ ↥L₁),
        ConnectedInPoset
          ⟨K₁, ψ₁, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup K₁,
            hK₁ ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hψ₁⟩
          ⟨L₁, η₁, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup L₁,
            hL₁ ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hη₁⟩ := by
    intro K₁ L₁ M hK₁ hL₁ hM hK₁M hL₁M ψ₁ hψ₁
    have hM_mem : M ∈ subgroupsAbove p e G :=
      mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup M, hM ▸ Nat.pow_lt_pow_right hp.one_lt
        (Nat.lt_trans (Nat.lt_succ_self e) (Nat.lt_succ_self (e + 1)))⟩
    obtain ⟨ω, hω_irr, hω_ψ₁⟩ := exists_irr_above_of_le hK₁M hψ₁
    obtain ⟨η₁, hη₁_irr, hω_η₁⟩ := exists_irr_below_of_le hL₁M hω_irr
    let xK₁ : SubgroupCharPoset p e G :=
      ⟨K₁, ψ₁, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup K₁,
        hK₁ ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hψ₁⟩
    let xM : SubgroupCharPoset p e G := ⟨M, ω, hM_mem, hω_irr⟩
    let xL₁ : SubgroupCharPoset p e G :=
      ⟨L₁, η₁, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup L₁,
        hL₁ ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hη₁_irr⟩
    exact ⟨η₁, hη₁_irr,
      (connectedInPoset_of_le (x := xK₁) (y := xM) ⟨hK₁M, hω_ψ₁⟩).trans
        (connectedInPoset_of_ge (x := xM) (y := xL₁) ⟨hL₁M, hω_η₁⟩)⟩
  suffices hmain : ∀ (m : ℕ) (K H : Subgroup G)
      (hK_card : Nat.card K = p ^ (e + 1)) (hH_card : Nat.card H = p ^ (e + 1)),
      p ^ (e + 1) - Nat.card ↥(K ⊓ H) ≤ m →
      ∀ {ψ : ↥K → ℂ} (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ ↥K),
        ∃ (φ : ↥H → ℂ) (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ ↥H),
          ConnectedInPoset
            ⟨K, ψ, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup K,
              hK_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hψ⟩
            ⟨H, φ, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup H,
              hH_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hφ⟩ by
    exact hmain (p ^ (e + 1)) K H hK_card hH_card (Nat.sub_le _ _) hψ
  intro m
  induction m with
  | zero =>
      intro K H hK_card hH_card hm ψ hψ
      have hle : p ^ (e + 1) ≤ Nat.card ↥(K ⊓ H) :=
        Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hm)
      have hKH_eq_K : K ⊓ H = K :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hK_card]; exact hle)
      have hKH_eq_H : K ⊓ H = H :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hH_card]; exact hle)
      have hKH : K = H := hKH_eq_K.symm.trans hKH_eq_H
      subst hKH
      exact ⟨ψ, hψ, ConnectedInPoset.refl _⟩
  | succ m ih =>
      intro K H hK_card hH_card hm ψ hψ
      by_cases hKH : K = H
      · subst hKH
        exact ⟨ψ, hψ, ConnectedInPoset.refl _⟩
      · let D : Subgroup G := K ⊓ H
        have hD_lt_K : D < K := by
          refine lt_of_le_of_ne inf_le_left fun heq ↦ hKH ?_
          exact Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_right) (by rw [hK_card, hH_card])
        have hD_lt_H : D < H := by
          refine lt_of_le_of_ne inf_le_right fun heq ↦ hKH ?_
          exact (Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_left) (by rw [hK_card, hH_card])).symm
        let N : Subgroup G := Subgroup.normalizer (D : Set G)
        have hD_le_N : D ≤ N := @Subgroup.le_normalizer G _ D
        have hD_lt_KN : D < K ⊓ N := by
          have hD_sub_lt : D.subgroupOf K < ⊤ := by
            rw [lt_top_iff_ne_top, ne_eq, Subgroup.subgroupOf_eq_top]
            exact not_le_of_gt hD_lt_K
          obtain ⟨⟨a, haK⟩, ha_norm, ha_not⟩ := IsConcreteLE.exists_of_lt
            ((Group.normalizerCondition_of_isNilpotent (G := ↥K)) (D.subgroupOf K) hD_sub_lt)
          refine lt_of_le_of_ne (le_inf inf_le_left hD_le_N) fun heq ↦ ha_not ?_
          rw [Subgroup.mem_subgroupOf]
          have haN : a ∈ N := by
            rw [Subgroup.mem_normalizer_iff] at ha_norm ⊢
            intro g
            refine ⟨fun hg ↦ (ha_norm ⟨g, (inf_le_left : D ≤ K) hg⟩).mp hg, fun hg ↦ ?_⟩
            have hgK : g ∈ K := by
              simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem haK)
                ((inf_le_left : D ≤ K) hg)) haK
            exact (ha_norm ⟨g, hgK⟩).mpr hg
          have haKN : a ∈ K ⊓ N := ⟨haK, haN⟩
          rwa [← heq] at haKN
        have hD_lt_HN : D < H ⊓ N := by
          have hD_sub_lt : D.subgroupOf H < ⊤ := by
            rw [lt_top_iff_ne_top, ne_eq, Subgroup.subgroupOf_eq_top]
            exact not_le_of_gt hD_lt_H
          obtain ⟨⟨b, hbH⟩, hb_norm, hb_not⟩ := IsConcreteLE.exists_of_lt
            ((Group.normalizerCondition_of_isNilpotent (G := ↥H)) (D.subgroupOf H) hD_sub_lt)
          refine lt_of_le_of_ne (le_inf inf_le_right hD_le_N) fun heq ↦ hb_not ?_
          rw [Subgroup.mem_subgroupOf]
          have hbN : b ∈ N := by
            rw [Subgroup.mem_normalizer_iff] at hb_norm ⊢
            intro g
            refine ⟨fun hg ↦ (hb_norm ⟨g, (inf_le_right : D ≤ H) hg⟩).mp hg, fun hg ↦ ?_⟩
            have hgH : g ∈ H := by
              simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hbH)
                ((inf_le_right : D ≤ H) hg)) hbH
            exact (hb_norm ⟨g, hgH⟩).mpr hg
          have hbHN : b ∈ H ⊓ N := ⟨hbH, hbN⟩
          rwa [← heq] at hbHN
        let _ : (D.subgroupOf N).Normal := ⟨fun ⟨d, hdN⟩ hdD ⟨n, hnN⟩ ↦ by
          rw [Subgroup.mem_subgroupOf] at hdD ⊢
          exact (Subgroup.mem_normalizer_iff.mp hnN d).mp hdD⟩
        let Q := N ⧸ D.subgroupOf N
        let π : N →* Q := QuotientGroup.mk' (D.subgroupOf N)
        have hQ_pg : IsPGroup p Q := (hG.to_subgroup N).to_quotient (D.subgroupOf N)
        let A' : Subgroup Q := ((K ⊓ N).subgroupOf N).map π
        let B' : Subgroup Q := ((H ⊓ N).subgroupOf N).map π
        have hA'_ne : A' ≠ ⊥ := by
          intro hbot
          obtain ⟨a, haKN, haD⟩ := IsConcreteLE.exists_of_lt hD_lt_KN
          have hmem : π ⟨a, haKN.2⟩ ∈ A' :=
            Subgroup.mem_map.mpr ⟨⟨a, haKN.2⟩, haKN, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          exact haD ((QuotientGroup.eq_one_iff (⟨a, haKN.2⟩ : ↥N)).mp hmem)
        have hB'_ne : B' ≠ ⊥ := by
          intro hbot
          obtain ⟨b, hbHN, hbD⟩ := IsConcreteLE.exists_of_lt hD_lt_HN
          have hmem : π ⟨b, hbHN.2⟩ ∈ B' :=
            Subgroup.mem_map.mpr ⟨⟨b, hbHN.2⟩, hbHN, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          exact hbD ((QuotientGroup.eq_one_iff (⟨b, hbHN.2⟩ : ↥N)).mp hmem)
        let U : Subgroup Q := A' ⊔ B'
        have hU_ne : U ≠ ⊥ := ne_bot_of_le_ne_bot hA'_ne le_sup_left
        have hU_pg : IsPGroup p U := hQ_pg.to_subgroup U
        obtain ⟨u₀, hu₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hU_ne
        let _ : Nontrivial U := ⟨⟨u₀, 1, hu₀_ne⟩⟩
        have hZU_ne : Subgroup.center U ≠ ⊥ := by
          obtain ⟨z_a, z_b, hzab⟩ := hU_pg.center_nontrivial.exists_pair_ne
          by_cases hza : z_a = 1
          · subst hza
            exact Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨z_b, hzab.symm⟩
          · exact Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨z_a, hza⟩
        obtain ⟨z₀, hz₀_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZU_ne
        let _ : Nontrivial ↥(Subgroup.zpowers (z₀ : U)) :=
          ⟨⟨⟨(z₀ : U), Subgroup.mem_zpowers (z₀ : U)⟩, 1,
            fun h1 ↦ (Subtype.coe_ne_coe.mpr hz₀_ne)
              (congrArg (Subtype.val : ↥(Subgroup.zpowers (z₀ : U)) → U) h1)⟩⟩
        obtain ⟨z₁, hz₁_ord⟩ :=
          exists_orderOf_eq_prime_of_isPGroup hp (hU_pg.to_subgroup (Subgroup.zpowers (z₀ : U)))
        have hz₁_center : (z₁ : U) ∈ Subgroup.center U := by
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z₁.2
          rw [← hk]
          exact Subgroup.zpow_mem (Subgroup.center U) z₀.2 k
        obtain ⟨a₀', ha₀'_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hA'_ne
        let _ : Nontrivial ↥A' := ⟨⟨a₀', 1, ha₀'_ne⟩⟩
        obtain ⟨a₁, ha₁_ord⟩ :=
          exists_orderOf_eq_prime_of_isPGroup hp (hQ_pg.to_subgroup A')
        obtain ⟨b₀', hb₀'_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hB'_ne
        let _ : Nontrivial ↥B' := ⟨⟨b₀', 1, hb₀'_ne⟩⟩
        obtain ⟨b₁, hb₁_ord⟩ :=
          exists_orderOf_eq_prime_of_isPGroup hp (hQ_pg.to_subgroup B')
        have hcomm_a : Commute ((z₁ : U) : Q) (a₁ : Q) :=
          congrArg Subtype.val
            (Subgroup.mem_center_iff.mp hz₁_center ⟨(a₁ : Q), Subgroup.mem_sup_left a₁.2⟩).symm
        have hcomm_b : Commute ((z₁ : U) : Q) (b₁ : Q) :=
          congrArg Subtype.val
            (Subgroup.mem_center_iff.mp hz₁_center ⟨(b₁ : Q), Subgroup.mem_sup_right b₁.2⟩).symm
        let C_z : Subgroup Q := Subgroup.zpowers ((z₁ : U) : Q)
        let C_a : Subgroup Q := Subgroup.zpowers (a₁ : Q)
        let C_b : Subgroup Q := Subgroup.zpowers (b₁ : Q)
        have hCz_card : Nat.card C_z = p := by
          rw [Nat.card_zpowers, Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz₁_ord]
        have hCa_card : Nat.card C_a = p := by
          rw [Nat.card_zpowers, Subgroup.orderOf_coe, ha₁_ord]
        have hCb_card : Nat.card C_b = p := by
          rw [Nat.card_zpowers, Subgroup.orderOf_coe, hb₁_ord]
        obtain ⟨d, hd⟩ := (hG.to_subgroup D).exists_card_eq
        have hd_lt : d < e + 1 := by
          have hlt : Nat.card D < Nat.card K := subgroup_card_lt_of_lt hD_lt_K
          rw [hd, hK_card] at hlt
          exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
        have hp_lt : p ^ d < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt hd_lt
        have hp_pow_dvd_G : p ^ (e + 1) ∣ Nat.card G := by
          rw [← hK_card]
          exact Subgroup.card_subgroup_dvd_card K
        let L_z : Subgroup G := (C_z.comap π).map N.subtype
        have hLz_card : Nat.card L_z = p ^ (d + 1) := by
          rw [card_comap_mk_map_subtype hD_le_N C_z, hd, hCz_card, pow_succ]
        let L_a : Subgroup G := (C_a.comap π).map N.subtype
        have hLa_card : Nat.card L_a = p ^ (d + 1) := by
          rw [card_comap_mk_map_subtype hD_le_N C_a, hd, hCa_card, pow_succ]
        have hD_lt_KLa : D < K ⊓ L_a := by
          obtain ⟨⟨y, hyN⟩, hyKN, hy_eq⟩ := Subgroup.mem_map.mp a₁.2
          have hyD : y ∉ D := by
            intro hyD
            have h1 : (a₁ : Q) = 1 :=
              hy_eq.symm.trans ((QuotientGroup.eq_one_iff (⟨y, hyN⟩ : ↥N)).mpr hyD)
            rw [← Subgroup.orderOf_coe, h1, orderOf_one] at ha₁_ord
            exact hp.ne_one ha₁_ord.symm
          have hyLa : y ∈ L_a := by
            refine Subgroup.mem_map.mpr ⟨⟨y, hyN⟩, ?_, rfl⟩
            change π ⟨y, hyN⟩ ∈ C_a
            rw [hy_eq]
            exact Subgroup.mem_zpowers _
          refine lt_of_le_of_ne (le_inf inf_le_left ?_) fun heq ↦ hyD ?_
          · intro g hg
            refine Subgroup.mem_map.mpr ⟨⟨g, hD_le_N hg⟩, ?_, rfl⟩
            change π ⟨g, hD_le_N hg⟩ ∈ C_a
            have h1 : π ⟨g, hD_le_N hg⟩ = 1 :=
              (QuotientGroup.eq_one_iff (⟨g, hD_le_N hg⟩ : ↥N)).mpr hg
            rw [h1]
            exact C_a.one_mem
          · have hym : y ∈ K ⊓ L_a := ⟨hyKN.1, hyLa⟩
            rwa [← heq] at hym
        let L_b : Subgroup G := (C_b.comap π).map N.subtype
        have hLb_card : Nat.card L_b = p ^ (d + 1) := by
          rw [card_comap_mk_map_subtype hD_le_N C_b, hd, hCb_card, pow_succ]
        have hD_lt_HLb : D < H ⊓ L_b := by
          obtain ⟨⟨y, hyN⟩, hyHN, hy_eq⟩ := Subgroup.mem_map.mp b₁.2
          have hyD : y ∉ D := by
            intro hyD
            have h1 : (b₁ : Q) = 1 :=
              hy_eq.symm.trans ((QuotientGroup.eq_one_iff (⟨y, hyN⟩ : ↥N)).mpr hyD)
            rw [← Subgroup.orderOf_coe, h1, orderOf_one] at hb₁_ord
            exact hp.ne_one hb₁_ord.symm
          have hyLb : y ∈ L_b := by
            refine Subgroup.mem_map.mpr ⟨⟨y, hyN⟩, ?_, rfl⟩
            change π ⟨y, hyN⟩ ∈ C_b
            rw [hy_eq]
            exact Subgroup.mem_zpowers _
          refine lt_of_le_of_ne (le_inf inf_le_right ?_) fun heq ↦ hyD ?_
          · intro g hg
            refine Subgroup.mem_map.mpr ⟨⟨g, hD_le_N hg⟩, ?_, rfl⟩
            change π ⟨g, hD_le_N hg⟩ ∈ C_b
            have h1 : π ⟨g, hD_le_N hg⟩ = 1 :=
              (QuotientGroup.eq_one_iff (⟨g, hD_le_N hg⟩ : ↥N)).mpr hg
            rw [h1]
            exact C_b.one_mem
          · have hym : y ∈ H ⊓ L_b := ⟨hyHN.1, hyLb⟩
            rwa [← heq] at hym
        have htop_dvd : p ^ (e + 1) ∣ Nat.card ↥(⊤ : Subgroup G) := by
          rwa [Subgroup.card_top]
        have hbridge1 : ∃ (M_z : Subgroup G) (hMz : Nat.card M_z = p ^ (e + 1))
            (η_z : ↥M_z → ℂ) (hη_z : η_z ∈ TauCeti.irreducibleCharacters ℂ ↥M_z),
            L_z ≤ M_z ∧
            ConnectedInPoset
              ⟨K, ψ, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup K,
                hK_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hψ⟩
              ⟨M_z, η_z, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup M_z,
                hMz ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hη_z⟩ := by
          let W_za := C_z ⊔ C_a
          let M_za : Subgroup G := (W_za.comap π).map N.subtype
          have hMza_dvd : Nat.card M_za ∣ p ^ (d + 2) := by
            rw [card_comap_mk_map_subtype hD_le_N W_za, hd, pow_add]
            exact mul_dvd_mul_left _
              (card_sup_zpowers_dvd_sq hp
                (by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz₁_ord])
                (by rw [Subgroup.orderOf_coe, ha₁_ord]) hcomm_a)
          have hLz_le_Mza : L_z ≤ M_za :=
            Subgroup.map_mono (Subgroup.comap_mono le_sup_left)
          have hLa_le_Mza : L_a ≤ M_za :=
            Subgroup.map_mono (Subgroup.comap_mono le_sup_right)
          by_cases hde : d + 2 ≤ e + 1
          · have hMza_dvd' : Nat.card M_za ∣ p ^ (e + 1) :=
              hMza_dvd.trans (Nat.pow_dvd_pow p hde)
            obtain ⟨M_z, hMz_card, hMza_le, -⟩ :=
              Sylow.exists_subgroup_card_pow_prime_le_le hp hMza_dvd' htop_dvd (le_top : M_za ≤ ⊤)
            have hKH_card : Nat.card ↥(K ⊓ H) = p ^ d := hd
            have hD_lt_KMz : D < K ⊓ M_z :=
              lt_of_lt_of_le hD_lt_KLa
                (le_inf inf_le_left (inf_le_right.trans (hLa_le_Mza.trans hMza_le)))
            have hstep_dec : p ^ (e + 1) - Nat.card ↥(K ⊓ M_z) ≤ m := by
              have hlt : Nat.card D < Nat.card ↥(K ⊓ M_z) := subgroup_card_lt_of_lt hD_lt_KMz
              rw [hd] at hlt
              omega
            obtain ⟨η_z, hη_z, hconn⟩ := ih K M_z hK_card hMz_card hstep_dec hψ
            exact ⟨M_z, hMz_card, η_z, hη_z, hLz_le_Mza.trans hMza_le, hconn⟩
          · have hde_eq : d = e := by omega
            have hD_card_e : Nat.card D = p ^ e := by rw [hd, hde_eq]
            have hK_le_N : K ≤ N := by
              have hidx : (D.subgroupOf K).index = p := by
                have hmul := Subgroup.card_mul_index (D.subgroupOf K)
                have hsub_card : Nat.card ↥(D.subgroupOf K) = p ^ e := by
                  have heqv : ↥(D.subgroupOf K) ≃* ↥D :=
                    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
                      invFun := fun y ↦ ⟨⟨y.1, (inf_le_left : D ≤ K) y.2⟩, y.2⟩
                      left_inv := fun _ ↦ rfl
                      right_inv := fun _ ↦ rfl
                      map_mul' := fun _ _ ↦ rfl }
                  exact (Nat.card_congr heqv.toEquiv).trans hD_card_e
                rw [hsub_card, hK_card, pow_succ] at hmul
                exact Nat.mul_left_cancel (Nat.pow_pos hp.pos) hmul
              have hcoatom : IsCoatom (D.subgroupOf K) := by
                refine ⟨fun htop ↦ hp.ne_one ?_, fun M hM ↦ ?_⟩
                · rw [htop, Subgroup.index_top] at hidx
                  exact hidx.symm
                · have hdvd_idx : M.index ∣ (D.subgroupOf K).index :=
                    Subgroup.index_dvd_of_le hM.le
                  rw [hidx] at hdvd_idx
                  rcases (Nat.dvd_prime hp).mp hdvd_idx with h1 | hp_idx
                  · exact Subgroup.index_eq_one.mp h1
                  · exfalso
                    have hcard_eq : Nat.card ↥(D.subgroupOf K) = Nat.card ↥M := by
                      have hm1 := Subgroup.card_mul_index (D.subgroupOf K)
                      have hm2 := Subgroup.card_mul_index M
                      rw [hidx] at hm1
                      rw [hp_idx] at hm2
                      exact Nat.mul_right_cancel hp.pos (hm1.trans hm2.symm)
                    exact hM.ne (Subgroup.eq_of_le_of_card_ge hM.le hcard_eq.ge)
              have hNorm : (D.subgroupOf K).Normal := by
                refine Subgroup.normalizer_eq_top_iff.mp (hcoatom.2 _ ?_)
                exact (Group.normalizerCondition_of_isNilpotent (G := ↥K))
                  (D.subgroupOf K) (lt_top_iff_ne_top.mpr hcoatom.1)
              intro k hk
              rw [Subgroup.mem_normalizer_iff]
              intro g
              refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
              · have hgK : g ∈ K := (inf_le_left : D ≤ K) hg
                have hconj := hNorm.conj_mem (⟨g, hgK⟩ : ↥K) hg (⟨k, hk⟩ : ↥K)
                simpa [Subgroup.mem_subgroupOf] using hconj
              · have hgK' : k * g * k⁻¹ ∈ K := (inf_le_left : D ≤ K) hg
                have hgK : g ∈ K := by
                  simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hk) hgK') hk
                have hconj := hNorm.conj_mem
                  (⟨k * g * k⁻¹, hgK'⟩ : ↥K) hg (⟨k, hk⟩ : ↥K)⁻¹
                simpa [Subgroup.mem_subgroupOf, mul_assoc] using hconj
            have hLa_le_K : L_a ≤ K := by
              rintro _ ⟨y, hyCa, rfl⟩
              obtain ⟨⟨k, hkN⟩, hkKN, hk_eq⟩ := Subgroup.mem_map.mp a₁.2
              change π y ∈ C_a at hyCa
              rw [Subgroup.mem_zpowers_iff] at hyCa
              obtain ⟨j, hj⟩ := hyCa
              have hquot : π (y * (⟨k, hkN⟩ : ↥N)⁻¹ ^ j) = 1 := by
                rw [map_mul, map_zpow, map_inv, hk_eq]
                have h2 : π y * (a₁ : Q)⁻¹ ^ j = (a₁ : Q) ^ j * (a₁ : Q)⁻¹ ^ j :=
                  congrArg (fun x : Q ↦ x * (a₁ : Q)⁻¹ ^ j) hj.symm
                rw [h2, inv_zpow, mul_inv_cancel]
              have hmemD : (y : G) * k⁻¹ ^ j ∈ D :=
                (QuotientGroup.eq_one_iff (y * (⟨k, hkN⟩ : ↥N)⁻¹ ^ j)).mp hquot
              have hprod : (y : G) = ((y : G) * k⁻¹ ^ j) * k ^ j := by group
              change (y : G) ∈ K
              rw [hprod]
              exact K.mul_mem ((inf_le_left : D ≤ K) hmemD) (K.zpow_mem hkKN.1 j)
            have hLa_eq_K : L_a = K :=
              Subgroup.eq_of_le_of_card_ge hLa_le_K (by rw [hLa_card, hde_eq, hK_card])
            have hK_le_Mza : K ≤ M_za := hLa_eq_K ▸ hLa_le_Mza
            have hLz_card_e : Nat.card L_z = p ^ (e + 1) := by rw [hLz_card, hde_eq]
            by_cases hMza_eq : Nat.card M_za = p ^ (e + 1)
            · have hK_eq_Mza : K = M_za :=
                Subgroup.eq_of_le_of_card_ge hK_le_Mza (by rw [hK_card, hMza_eq])
              have hLz_eq_Mza : L_z = M_za :=
                Subgroup.eq_of_le_of_card_ge hLz_le_Mza (by rw [hLz_card_e, hMza_eq])
              have hK_eq_Lz : K = L_z := hK_eq_Mza.trans hLz_eq_Mza.symm
              exact ⟨K, hK_card, ψ, hψ, hK_eq_Lz.symm.le, ConnectedInPoset.refl _⟩
            · obtain ⟨r, hr⟩ := (hG.to_subgroup M_za).exists_card_eq
              have hr_dvd : p ^ r ∣ p ^ (e + 2) := by
                rw [← hr]
                exact hde_eq ▸ hMza_dvd
              have hr_le : r ≤ e + 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hr_dvd
              have hr_ge : e + 1 ≤ r := by
                have hle : Nat.card K ≤ Nat.card M_za :=
                  Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hK_le_Mza)
                rw [hK_card, hr] at hle
                exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
              have hr_ne : r ≠ e + 1 := fun h_eq ↦
                hMza_eq (hr.trans (congrArg (p ^ ·) h_eq))
              have hr_eq : r = e + 2 := by omega
              have hMza_card_e2 : Nat.card M_za = p ^ (e + 2) := by rw [hr, hr_eq]
              obtain ⟨η_z, hη_z, hconn⟩ :=
                hstep_same_M K L_z M_za hK_card hLz_card_e hMza_card_e2 hK_le_Mza hLz_le_Mza hψ
              exact ⟨L_z, hLz_card_e, η_z, hη_z, le_rfl, hconn⟩
        obtain ⟨M_z, hMz_card, η_z, hη_z, hLz_le_Mz, hconn1⟩ := hbridge1
        let W_zb := C_z ⊔ C_b
        let M_zb : Subgroup G := (W_zb.comap π).map N.subtype
        have hMzb_dvd : Nat.card M_zb ∣ p ^ (d + 2) := by
          rw [card_comap_mk_map_subtype hD_le_N W_zb, hd, pow_add]
          exact mul_dvd_mul_left _
            (card_sup_zpowers_dvd_sq hp
              (by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz₁_ord])
              (by rw [Subgroup.orderOf_coe, hb₁_ord]) hcomm_b)
        have hLz_le_Mzb : L_z ≤ M_zb :=
          Subgroup.map_mono (Subgroup.comap_mono le_sup_left)
        have hLb_le_Mzb : L_b ≤ M_zb :=
          Subgroup.map_mono (Subgroup.comap_mono le_sup_right)
        by_cases hde : d + 2 ≤ e + 1
        · have hMzb_dvd' : Nat.card M_zb ∣ p ^ (e + 1) :=
            hMzb_dvd.trans (Nat.pow_dvd_pow p hde)
          obtain ⟨M_b, hMb_card, hMzb_le, -⟩ :=
            Sylow.exists_subgroup_card_pow_prime_le_le hp hMzb_dvd' htop_dvd (le_top : M_zb ≤ ⊤)
          have hKH_card : Nat.card ↥(K ⊓ H) = p ^ d := hd
          have hD_lt_HMb : D < H ⊓ M_b :=
            lt_of_lt_of_le hD_lt_HLb
              (le_inf inf_le_left (inf_le_right.trans (hLb_le_Mzb.trans hMzb_le)))
          have hstep_dec : p ^ (e + 1) - Nat.card ↥(M_b ⊓ H) ≤ m := by
            rw [inf_comm]
            have hlt : Nat.card D < Nat.card ↥(H ⊓ M_b) := subgroup_card_lt_of_lt hD_lt_HMb
            rw [hd] at hlt
            omega
          by_cases hMz_eq_Mb : M_z = M_b
          · subst hMz_eq_Mb
            obtain ⟨φ, hφ, hconn2⟩ := ih M_z H hMz_card hH_card hstep_dec hη_z
            exact ⟨φ, hφ, hconn1.trans hconn2⟩
          · have hD_lt_MzMb : D < M_z ⊓ M_b := by
              have hLz_le : L_z ≤ M_z ⊓ M_b := le_inf hLz_le_Mz (hLz_le_Mzb.trans hMzb_le)
              have hD_lt_Lz : D < L_z := by
                refine lt_of_le_of_ne ?_ fun heq ↦ by
                  have hc : Nat.card D = Nat.card L_z :=
                    congrArg (fun S : Subgroup G ↦ Nat.card S) heq
                  rw [hd, hLz_card] at hc
                  exact Nat.ne_of_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self d)) hc
                intro g hg
                refine Subgroup.mem_map.mpr ⟨⟨g, hD_le_N hg⟩, ?_, rfl⟩
                change π ⟨g, hD_le_N hg⟩ ∈ C_z
                have h1 : π ⟨g, hD_le_N hg⟩ = 1 :=
                  (QuotientGroup.eq_one_iff (⟨g, hD_le_N hg⟩ : ↥N)).mpr hg
                rw [h1]
                exact C_z.one_mem
              exact lt_of_lt_of_le hD_lt_Lz hLz_le
            have hstep_dec1 : p ^ (e + 1) - Nat.card ↥(M_z ⊓ M_b) ≤ m := by
              have hlt : Nat.card D < Nat.card ↥(M_z ⊓ M_b) := subgroup_card_lt_of_lt hD_lt_MzMb
              rw [hd] at hlt
              omega
            obtain ⟨η_b, hη_b, hconn_mid⟩ := ih M_z M_b hMz_card hMb_card hstep_dec1 hη_z
            obtain ⟨φ, hφ, hconn2⟩ := ih M_b H hMb_card hH_card hstep_dec hη_b
            exact ⟨φ, hφ, (hconn1.trans hconn_mid).trans hconn2⟩
        · have hde_eq : d = e := by omega
          have hLz_card_e : Nat.card L_z = p ^ (e + 1) := by rw [hLz_card, hde_eq]
          have hLb_le_H : L_b ≤ H := by
            rintro _ ⟨y, hyCb, rfl⟩
            obtain ⟨⟨h, hhN⟩, hhHN, hh_eq⟩ := Subgroup.mem_map.mp b₁.2
            change π y ∈ C_b at hyCb
            rw [Subgroup.mem_zpowers_iff] at hyCb
            obtain ⟨j, hj⟩ := hyCb
            have hquot : π (y * (⟨h, hhN⟩ : ↥N)⁻¹ ^ j) = 1 := by
              rw [map_mul, map_zpow, map_inv, hh_eq]
              have h2 : π y * (b₁ : Q)⁻¹ ^ j = (b₁ : Q) ^ j * (b₁ : Q)⁻¹ ^ j :=
                congrArg (fun x : Q ↦ x * (b₁ : Q)⁻¹ ^ j) hj.symm
              rw [h2, inv_zpow, mul_inv_cancel]
            have hmemD : (y : G) * h⁻¹ ^ j ∈ D :=
              (QuotientGroup.eq_one_iff (y * (⟨h, hhN⟩ : ↥N)⁻¹ ^ j)).mp hquot
            have hprod : (y : G) = ((y : G) * h⁻¹ ^ j) * h ^ j := by group
            change (y : G) ∈ H
            rw [hprod]
            exact H.mul_mem ((inf_le_right : D ≤ H) hmemD) (H.zpow_mem hhHN.1 j)
          have hLb_eq_H : L_b = H :=
            Subgroup.eq_of_le_of_card_ge hLb_le_H (by rw [hLb_card, hde_eq, hH_card])
          have hH_le_Mzb : H ≤ M_zb := hLb_eq_H ▸ hLb_le_Mzb
          have hMz_eq_Lz : M_z = L_z :=
            (Subgroup.eq_of_le_of_card_ge hLz_le_Mz (by rw [hMz_card, hLz_card_e])).symm
          by_cases hMzb_eq : Nat.card M_zb = p ^ (e + 1)
          · have hLz_eq_Mzb : L_z = M_zb :=
              Subgroup.eq_of_le_of_card_ge hLz_le_Mzb (by rw [hLz_card_e, hMzb_eq])
            have hH_eq_Mzb : H = M_zb :=
              Subgroup.eq_of_le_of_card_ge hH_le_Mzb (by rw [hH_card, hMzb_eq])
            have hMz_eq_H : M_z = H := hMz_eq_Lz.trans (hLz_eq_Mzb.trans hH_eq_Mzb.symm)
            subst hMz_eq_H
            exact ⟨η_z, hη_z, hconn1⟩
          · obtain ⟨r, hr⟩ := (hG.to_subgroup M_zb).exists_card_eq
            have hr_dvd : p ^ r ∣ p ^ (e + 2) := by
              rw [← hr]
              exact hde_eq ▸ hMzb_dvd
            have hr_le : r ≤ e + 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hr_dvd
            have hr_ge : e + 1 ≤ r := by
              have hle : Nat.card H ≤ Nat.card M_zb :=
                Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hH_le_Mzb)
              rw [hH_card, hr] at hle
              exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
            have hr_ne : r ≠ e + 1 := fun h_eq ↦
              hMzb_eq (hr.trans (congrArg (p ^ ·) h_eq))
            have hr_eq : r = e + 2 := by omega
            have hMzb_card_e2 : Nat.card M_zb = p ^ (e + 2) := by rw [hr, hr_eq]
            obtain ⟨φ, hφ, hconn2⟩ :=
              hstep_same_M M_z H M_zb hMz_card hH_card hMzb_card_e2
                (hMz_eq_Lz ▸ hLz_le_Mzb) hH_le_Mzb hη_z
            exact ⟨φ, hφ, hconn1.trans hconn2⟩

/-- **Lemma 2.1 (`An_affirmative_answer.tex:263-268`, Meng–Yang, Lemma 4)**: Let $G$ be a finite
$p$-group and $H \le G$ with $|H| \ge p^{e+1}$. Then every connected component in
$\pi_0(\Gamma_{p,e}(G))$ contains $(H, \varphi)$ for some $\varphi \in \mathrm{Irr}(H)$, i.e.,
$\pi_0(\Gamma_{p,e}(G)) = \{[(H, \varphi)] \mid \varphi \in \mathrm{Irr}(H)\}$. -/
theorem piZero_eq_range_of_le_card (hp : p.Prime) (hG : IsPGroup p G)
    {H : Subgroup G} (hH_le : p ^ (e + 1) ≤ Nat.card H) :
    Set.univ =
      Set.range (fun φ : TauCeti.irreducibleCharacters ℂ ↥H ↦
        piZeroMk (p := p) (e := e) (G := G)
          ⟨H, φ.1, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup H,
            lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)) hH_le⟩, φ.2⟩) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hH_mem : H ∈ subgroupsAbove p e G :=
    mem_subgroupsAbove_iff.mpr
      ⟨hG.to_subgroup H, lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)) hH_le⟩
  obtain ⟨H₀, hH₀_card, hH₀_le⟩ :=
    exists_subgroup_card_pow_succ_le_of_mem_subgroupsAbove hp hH_mem
  ext c
  simp only [Set.mem_univ, Set.mem_range, true_iff]
  obtain ⟨x, rfl⟩ := piZeroMk_surjective c
  obtain ⟨K₀, hK₀_card, hK₀_le⟩ :=
    exists_subgroup_card_pow_succ_le_of_mem_subgroupsAbove hp x.mem_subgroupsAbove
  obtain ⟨ψ₀, hψ₀_irr, hx_ψ₀⟩ := exists_irr_below_of_le hK₀_le x.mem_irr
  obtain ⟨φ₀, hφ₀_irr, hψ₀_φ₀⟩ :=
    exists_irr_connectedInPoset_of_card_eq_pow_succ hp hG hK₀_card hH₀_card hψ₀_irr
  obtain ⟨φ, hφ_irr, hφ_φ₀⟩ := exists_irr_above_of_le hH₀_le hφ₀_irr
  refine ⟨⟨φ, hφ_irr⟩, ?_⟩
  rw [piZeroMk_eq_iff]
  let xK₀ : SubgroupCharPoset p e G :=
    ⟨K₀, ψ₀, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup K₀,
      hK₀_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hψ₀_irr⟩
  let xH₀ : SubgroupCharPoset p e G :=
    ⟨H₀, φ₀, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup H₀,
      hH₀_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩, hφ₀_irr⟩
  let xH : SubgroupCharPoset p e G :=
    ⟨H, φ, mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup H,
      lt_of_lt_of_le (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)) hH_le⟩, hφ_irr⟩
  exact (((connectedInPoset_of_ge (x := x) (y := xK₀) ⟨hK₀_le, hx_ψ₀⟩).trans hψ₀_φ₀).trans
    (connectedInPoset_of_le (x := xH₀) (y := xH) ⟨hH₀_le, hφ_φ₀⟩)).symm

/-- **Theorem 2.3 (`An_affirmative_answer.tex:349-356`, Inequalities)**: Let $G$ be a finite
$p$-group with $p^{e+1} \mid |G|$, and let $I = \bigcap_{|H| = p^{e+1}} H$. Then
$$|I \cap Z(G)| \le |\pi_0(\Gamma_{p,e}(G))| \le |\mathrm{Irr}(I)|.$$ -/
theorem card_inf_center_le_card_piZero_le_card_irr (hp : p.Prime) (hG : IsPGroup p G)
    (hdvd : p ^ (e + 1) ∣ Nat.card G) :
    Nat.card ↥(intersectionOrderSucc p e G ⊓ Subgroup.center G) ≤
      Nat.card (piZero p e G) ∧
    Nat.card (piZero p e G) ≤
      Nat.card (TauCeti.irreducibleCharacters ℂ ↥(intersectionOrderSucc p e G)) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let I : Subgroup G := intersectionOrderSucc p e G
  refine ⟨?_, ?_⟩
  · -- Lower bound: `|I ⊓ Z(G)| ≤ |π₀(Γ_{p,e}(G))|`
    let C : Subgroup G := I ⊓ Subgroup.center G
    by_cases hC_bot : C = ⊥
    · have hC_card : Nat.card ↥C = 1 := by
        rw [hC_bot]
        exact Subgroup.card_bot
      rw [hC_card]
      obtain ⟨H₀, hH₀_card⟩ := Sylow.exists_subgroup_card_pow_prime p (n := e + 1) hdvd
      have hH₀_mem : H₀ ∈ subgroupsAbove p e G :=
        mem_subgroupsAbove_iff.mpr
          ⟨hG.to_subgroup H₀, hH₀_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩
      let χ₀ : ↥H₀ → ℂ := fun _ ↦ 1
      have hχ₀_irr : χ₀ ∈ TauCeti.irreducibleCharacters ℂ ↥H₀ := by
        have h1 : (FDRep.ofLinearCharacter (1 : ↥H₀ →* ℂˣ)).character = χ₀ := by
          ext h
          exact FDRep.char_ofLinearCharacter (1 : ↥H₀ →* ℂˣ) h
        rw [← h1]
        exact FDRep.character_mem_irreducibleCharacters _
      have _ : Nonempty (piZero p e G) := ⟨piZeroMk ⟨H₀, χ₀, hH₀_mem, hχ₀_irr⟩⟩
      exact Nat.card_pos
    · have hC_pg : IsPGroup p C := hG.to_subgroup C
      obtain ⟨k, hk⟩ := hC_pg.exists_card_eq
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq0 : k = 0 := by omega
        rw [hk_eq0, pow_zero] at hk
        exact hC_bot (Subgroup.card_eq_one.mp hk)
      let f : ℕ := k - 1
      have hk_succ : k = f + 1 := by omega
      have hC_card : Nat.card ↥C = p ^ (f + 1) := by rw [hk, hk_succ]
      have _ : IsMulCommutative ↥C := by
        refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
        exact (Subgroup.mem_center_iff.mp a.2.2 b.1).symm
      have hC_le_Z : C ≤ Subgroup.center G := inf_le_right
      have hC_le_H : ∀ x : SubgroupCharPoset p e G, C ≤ x.subgroup := fun x ↦
        inf_le_left.trans (intersectionOrderSucc_le_of_mem_subgroupsAbove hp x.mem_subgroupsAbove)
      have huniq : ∀ x : SubgroupCharPoset p e G,
          ∃! β : ↥C → ℂ, β ∈ TauCeti.irreducibleCharacters ℂ ↥C ∧
            charInner (x.char ∘ Subgroup.inclusion (hC_le_H x)) β ≠ 0 := fun x ↦
        existsUnique_constituent_of_le_center (hC_le_H x) hC_le_Z x.mem_irr
      have htop_C : (⊤ : Subgroup ↥C) ∈ subgroupsAbove p f ↥C := by
        refine mem_subgroupsAbove_iff.mpr ⟨hC_pg.to_subgroup ⊤, ?_⟩
        rw [Subgroup.card_top, hC_card]
        exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self f)
      let φ_map : SubgroupCharPoset p e G → SubgroupCharPoset p f ↥C := fun x ↦
        ⟨⊤, (huniq x).choose ∘ Subgroup.topEquiv, htop_C,
          comp_mem_irr_of_mulEquiv Subgroup.topEquiv (huniq x).choose_spec.1.1⟩
      have hmono : Monotone φ_map := by
        intro x y hxy
        obtain ⟨hsub, hchar⟩ := hxy
        have htrans := charInner_res_trans_ne_zero (hC_le_H x) hsub
          y.mem_irr x.mem_irr (huniq x).choose_spec.1.1 hchar (huniq x).choose_spec.1.2
        have hsame : (huniq x).choose = (huniq y).choose :=
          (huniq y).unique ⟨(huniq x).choose_spec.1.1, htrans⟩ (huniq y).choose_spec.1
        have heq : φ_map x = φ_map y := by
          refine SubgroupCharPoset.ext rfl (heq_of_eq ?_)
          dsimp only [φ_map]
          rw [hsame]
        exact heq.le
      have hsurj : Function.Surjective φ_map := by
        intro y
        have hy_top : y.subgroup = ⊤ := by
          have hle1 : p ^ (f + 1) ≤ Nat.card y.subgroup :=
            pow_succ_le_card_of_mem_subgroupsAbove hp y.mem_subgroupsAbove
          have hle2 : Nat.card y.subgroup ≤ Nat.card ↥C :=
            Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card y.subgroup)
          rw [hC_card] at hle2
          exact Subgroup.eq_top_of_card_eq y.subgroup ((le_antisymm hle2 hle1).trans hC_card.symm)
        let eqvTop : ↥C ≃* ↥y.subgroup :=
          Subgroup.topEquiv.symm.trans
            { toFun := fun z ↦ ⟨z.1, hy_top.symm ▸ trivial⟩
              invFun := fun z ↦ ⟨z.1, trivial⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
        let β : ↥C → ℂ := y.char ∘ eqvTop
        have hβ_irr : β ∈ TauCeti.irreducibleCharacters ℂ ↥C :=
          comp_mem_irr_of_mulEquiv eqvTop y.mem_irr
        obtain ⟨H₀, hH₀_card⟩ := Sylow.exists_subgroup_card_pow_prime p (n := e + 1) hdvd
        have hH₀_mem : H₀ ∈ subgroupsAbove p e G :=
          mem_subgroupsAbove_iff.mpr
            ⟨hG.to_subgroup H₀, hH₀_card ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩
        have hC_H₀ : C ≤ H₀ :=
          inf_le_left.trans (intersectionOrderSucc_le_of_mem_subgroupsAbove hp hH₀_mem)
        obtain ⟨α, hα_irr, hα_β⟩ := exists_irr_above_of_le hC_H₀ hβ_irr
        let x : SubgroupCharPoset p e G := ⟨H₀, α, hH₀_mem, hα_irr⟩
        have hchoose : (huniq x).choose = β :=
          ((huniq x).unique ⟨hβ_irr, hα_β⟩ (huniq x).choose_spec.1).symm
        refine ⟨x, ?_⟩
        rcases y with ⟨Hy, ψy, hy1, hy2⟩
        dsimp only at hy_top
        subst hy_top
        refine SubgroupCharPoset.ext rfl (heq_of_eq ?_)
        dsimp only [φ_map]
        rw [hchoose]
        ext c
        rfl
      calc Nat.card ↥C
          = Nat.card (piZero p f ↥C) :=
            (card_piZero_of_isMulCommutative_of_card_eq_pow_succ hp hC_card).symm
        _ ≤ Nat.card (piZero p e G) :=
            card_piZero_le_of_surjective_monotone φ_map hmono hsurj
  · -- Upper bound: `|π₀(Γ_{p,e}(G))| ≤ |Irr(I)|`
    obtain ⟨n, L, hL_card, hL_iInf⟩ := exists_tuple_iInf_eq_intersectionOrderSucc hp hdvd
    let L' : Fin (n + 3) → Subgroup G := Fin.snoc L (L 0)
    have hL'_card : ∀ j : Fin (n + 3), Nat.card (L' j) = p ^ (e + 1) := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [L', Fin.snoc_last]
        exact hL_card 0
      · simp only [L', Fin.snoc_castSucc]
        exact hL_card i
    have hL'_mem : ∀ j : Fin (n + 3), L' j ∈ subgroupsAbove p e G := fun j ↦
      mem_subgroupsAbove_iff.mpr
        ⟨hG.to_subgroup (L' j),
          hL'_card j ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)⟩
    have hL'_iInf : (⨅ j : Fin (n + 3), L' j) = I := by
      ext g
      simp only [L', Subgroup.mem_iInf]
      refine ⟨fun hg ↦ ?_, fun hg j ↦ ?_⟩
      · have hmem_iInf : g ∈ ⨅ i : Fin (n + 2), L i := by
          rw [Subgroup.mem_iInf]
          intro i
          have hi := hg i.castSucc
          simpa only [Fin.snoc_castSucc] using hi
        rwa [hL_iInf] at hmem_iInf
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last]
          exact mem_intersectionOrderSucc_iff.mp hg (L 0) (hL_card 0)
        · simp only [Fin.snoc_castSucc]
          exact mem_intersectionOrderSucc_iff.mp hg (L i) (hL_card i)
    have hI_le_L0 : I ≤ L' 0 := hL'_iInf ▸ iInf_le L' 0
    let pickIrr : TauCeti.irreducibleCharacters ℂ ↥(L' 0) →
        TauCeti.irreducibleCharacters ℂ ↥I := fun α₀ ↦
      ⟨(exists_irr_below_of_le hI_le_L0 α₀.2).choose,
        (exists_irr_below_of_le hI_le_L0 α₀.2).choose_spec.1⟩
    let toComp : TauCeti.irreducibleCharacters ℂ ↥(L' 0) → piZero p e G := fun α₀ ↦
      piZeroMk ⟨L' 0, α₀.1, hL'_mem 0, α₀.2⟩
    have htoComp_surj : Function.Surjective toComp := by
      intro c
      have hrange := piZero_eq_range_of_le_card (e := e) hp hG (by rw [hL'_card 0])
      have hc : c ∈ Set.univ := Set.mem_univ c
      rw [hrange] at hc
      exact hc
    let c_default : piZero p e G := piZeroMk ⟨L' 0,
      (exists_irr_below_of_le (le_top : L' 0 ≤ ⊤)
        (FDRep.character_mem_irreducibleCharacters
          (FDRep.ofLinearCharacter (1 : ↥(⊤ : Subgroup G) →* ℂˣ)))).choose,
      hL'_mem 0,
      (exists_irr_below_of_le (le_top : L' 0 ≤ ⊤)
        (FDRep.character_mem_irreducibleCharacters
          (FDRep.ofLinearCharacter (1 : ↥(⊤ : Subgroup G) →* ℂˣ)))).choose_spec.1⟩
    let g : TauCeti.irreducibleCharacters ℂ ↥I → piZero p e G := fun γ ↦
      if hγ : ∃ α₀, pickIrr α₀ = γ then toComp hγ.choose else c_default
    have hg_surj : Function.Surjective g := by
      intro c
      obtain ⟨α₀, rfl⟩ := htoComp_surj c
      refine ⟨pickIrr α₀, ?_⟩
      dsimp only [g]
      split_ifs with hγ
      · let α₁ := hγ.choose
        have hsame_γ : pickIrr α₁ = pickIrr α₀ := hγ.choose_spec
        let γ : ↥I → ℂ := (pickIrr α₀).1
        have hγ_irr : γ ∈ TauCeti.irreducibleCharacters ℂ ↥I := (pickIrr α₀).2
        have hα₁_γ : charInner (α₁.1 ∘ Subgroup.inclusion hI_le_L0) γ ≠ 0 := by
          have hspec := (exists_irr_below_of_le hI_le_L0 α₁.2).choose_spec.2
          have heq_γ : (pickIrr α₁).1 = γ := congrArg Subtype.val hsame_γ
          dsimp only [pickIrr] at heq_γ
          rwa [heq_γ] at hspec
        have hα₀_γ : charInner (α₀.1 ∘ Subgroup.inclusion hI_le_L0) γ ≠ 0 :=
          (exists_irr_below_of_le hI_le_L0 α₀.2).choose_spec.2
        have hlast_eq : L' (Fin.last (n + 2)) = L' 0 := by simp [L']
        let eLast : ↥(L' (Fin.last (n + 2))) ≃* ↥(L' 0) :=
          { toFun := fun x ↦ ⟨x.1, hlast_eq ▸ x.2⟩
            invFun := fun x ↦ ⟨x.1, hlast_eq.symm ▸ x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        let α₀_last : ↥(L' (Fin.last (n + 2))) → ℂ := α₀.1 ∘ eLast
        have hα₀_last_irr : α₀_last ∈ TauCeti.irreducibleCharacters ℂ ↥(L' (Fin.last (n + 2))) :=
          comp_mem_irr_of_mulEquiv eLast α₀.2
        obtain ⟨A₁, -, hA₁⟩ := exists_simple_fdRep_of_mem_irr α₁.2
        obtain ⟨A₀, -, hA₀⟩ := exists_simple_fdRep_of_mem_irr hα₀_last_irr
        have hinf_ne : charInner
            (α₁.1 ∘ Subgroup.inclusion (iInf_le L' 0 : (⨅ j, L' j) ≤ L' 0))
            (α₀_last ∘ Subgroup.inclusion
              (iInf_le L' (Fin.last (n + 2)) : (⨅ j, L' j) ≤ L' (Fin.last (n + 2)))) ≠ 0 := by
          have h1 : α₁.1 ∘ Subgroup.inclusion (iInf_le L' 0 : (⨅ j, L' j) ≤ L' 0) =
              (resFDRepHom
                (Subgroup.inclusion (iInf_le L' 0 : (⨅ j, L' j) ≤ L' 0)) A₁).character := by
            ext k
            rw [character_resFDRepHom, Function.comp_apply, hA₁]
            rfl
          have h2 : α₀_last ∘ Subgroup.inclusion
              (iInf_le L' (Fin.last (n + 2)) : (⨅ j, L' j) ≤ L' (Fin.last (n + 2))) =
              (resFDRepHom (Subgroup.inclusion
                (iInf_le L' (Fin.last (n + 2)) : (⨅ j, L' j) ≤ L' (Fin.last (n + 2))))
                A₀).character := by
            ext k
            rw [character_resFDRepHom, Function.comp_apply, hA₀]
            rfl
          let eI : ↥(⨅ j : Fin (n + 3), L' j) ≃* ↥I :=
            { toFun := fun k ↦ ⟨k.1, hL'_iInf ▸ k.2⟩
              invFun := fun k ↦ ⟨k.1, hL'_iInf.symm ▸ k.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
          let γ' : ↥(⨅ j : Fin (n + 3), L' j) → ℂ := γ ∘ eI
          have hγ'_irr : γ' ∈ TauCeti.irreducibleCharacters ℂ ↥(⨅ j : Fin (n + 3), L' j) :=
            comp_mem_irr_of_mulEquiv eI hγ_irr
          let _ : Fintype ↥(⨅ j : Fin (n + 3), L' j) := Fintype.ofFinite _
          let _ : Fintype ↥I := Fintype.ofFinite _
          have hcard_I : Nat.card ↥(⨅ j : Fin (n + 3), L' j) = Nat.card ↥I :=
            Nat.card_congr eI.toEquiv
          have h1_γ' : charInner
              (resFDRepHom (Subgroup.inclusion (iInf_le L' 0 : (⨅ j, L' j) ≤ L' 0)) A₁).character
              γ' ≠ 0 := by
            rw [← h1, charInner_apply, hcard_I]
            rw [charInner_apply] at hα₁_γ
            have hs :
                (∑ k : ↥(⨅ j : Fin (n + 3), L' j),
                  (α₁.1 ∘ Subgroup.inclusion (iInf_le L' 0 : (⨅ j, L' j) ≤ L' 0)) k *
                    starRingEnd ℂ (γ' k)) =
                (∑ x : ↥I, (α₁.1 ∘ Subgroup.inclusion hI_le_L0) x * starRingEnd ℂ (γ x)) :=
              Fintype.sum_equiv eI.toEquiv _ _ fun _ ↦ rfl
            rw [hs]
            exact hα₁_γ
          have h2_γ' : charInner
              (resFDRepHom (Subgroup.inclusion
                (iInf_le L' (Fin.last (n + 2)) : (⨅ j, L' j) ≤ L' (Fin.last (n + 2))))
                A₀).character
              γ' ≠ 0 := by
            rw [← h2, charInner_apply, hcard_I]
            rw [charInner_apply] at hα₀_γ
            have hs :
                (∑ k : ↥(⨅ j : Fin (n + 3), L' j),
                  (α₀_last ∘ Subgroup.inclusion
                    (iInf_le L' (Fin.last (n + 2)) : (⨅ j, L' j) ≤ L' (Fin.last (n + 2)))) k *
                    starRingEnd ℂ (γ' k)) =
                (∑ x : ↥I, (α₀.1 ∘ Subgroup.inclusion hI_le_L0) x * starRingEnd ℂ (γ x)) :=
              Fintype.sum_equiv eI.toEquiv _ _ fun _ ↦ rfl
            rw [hs]
            exact hα₀_γ
          rw [h1, h2]
          exact charInner_fdRep_ne_zero_of_common_constituent _ _ hγ'_irr h1_γ' h2_γ'
        have hconn := connectedInPoset_of_chain_charInner_iInf_ne_zero
          hG (n + 1) L' hL'_mem α₁.2 hα₀_last_irr hinf_ne
        have heq_end : (⟨L' (Fin.last (n + 2)), α₀_last, hL'_mem (Fin.last (n + 2)),
            hα₀_last_irr⟩ : SubgroupCharPoset p e G) =
            ⟨L' 0, α₀.1, hL'_mem 0, α₀.2⟩ := by
          have hcoe_eq : ∀ {S T : Subgroup G} (_ : S = T) (x : ↥S) (y : ↥T),
              HEq x y → (x : G) = (y : G) := by
            rintro S _ rfl x y hxy
            exact congrArg Subtype.val (eq_of_heq hxy)
          refine SubgroupCharPoset.ext hlast_eq ?_
          refine Function.hfunext
            (congrArg (fun S : Subgroup G ↦ (↥S : Type u)) hlast_eq)
            fun x y hxy ↦ heq_of_eq ?_
          exact congrArg α₀.1 (Subtype.ext (hcoe_eq hlast_eq x y hxy))
        rw [heq_end] at hconn
        exact piZeroMk_eq_iff.mpr hconn
      · exact False.elim (hγ ⟨α₀, rfl⟩)
    exact Nat.card_le_card_of_surjective g hg_surj

/-- **Theorem 2.3 (`An_affirmative_answer.tex:349-356`, Connectivity Characterization)**: Let $G$ be
a finite $p$-group with $p^{e+1} \mid |G|$, and let $I = \bigcap_{|H| = p^{e+1}} H$. Then
$\Gamma_{p,e}(G)$ is connected if and only if $I = 1$. -/
theorem posetIsConnected_iff_intersectionOrderSucc_eq_bot (hp : p.Prime) (hG : IsPGroup p G)
    (hdvd : p ^ (e + 1) ∣ Nat.card G) :
    PosetIsConnected p e G ↔ intersectionOrderSucc p e G = ⊥ := by
  rw [posetIsConnected_iff_card_piZero_eq_one]
  obtain ⟨hlow, hhigh⟩ := card_inf_center_le_card_piZero_le_card_irr hp hG hdvd
  refine ⟨fun hconn ↦ ?_, fun hbot ↦ ?_⟩
  · have hle1 : Nat.card ↥(intersectionOrderSucc p e G ⊓ Subgroup.center G) ≤ 1 :=
      hconn ▸ hlow
    have hpos : 0 < Nat.card ↥(intersectionOrderSucc p e G ⊓ Subgroup.center G) := Nat.card_pos
    have heq1 : Nat.card ↥(intersectionOrderSucc p e G ⊓ Subgroup.center G) = 1 := by omega
    have hinf_bot : intersectionOrderSucc p e G ⊓ Subgroup.center G = ⊥ :=
      Subgroup.card_eq_one.mp heq1
    exact (intersectionOrderSucc_eq_bot_iff_inf_center_eq_bot hp hG).mpr hinf_bot
  · have _ : IsMulCommutative ↥(intersectionOrderSucc p e G) := by
      refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
      have ha : a.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ a.2)
      have hb : b.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ b.2)
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ha, hb]
    have hirr_card :
        Nat.card (TauCeti.irreducibleCharacters ℂ ↥(intersectionOrderSucc p e G)) = 1 := by
      rw [card_irreducibleCharacters_eq_card_of_isMulCommutative, hbot, Subgroup.card_bot]
    have hlow_pos : 1 ≤ Nat.card (piZero p e G) := by
      have hpos : 0 < Nat.card ↥(intersectionOrderSucc p e G ⊓ Subgroup.center G) := Nat.card_pos
      omega
    rw [hirr_card] at hhigh
    omega

end MainResults

end Papers.arxiv_2602_13354
