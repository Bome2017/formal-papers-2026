module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `0` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `0` (`highMask 20 S = 0`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard0`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard0`
- `Papers.arxiv_2604_24412.card_h8_shard0`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard0_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 7 0 = true := by decide

private theorem propertyK1_h8_shard0_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 65536 = true := by decide

private theorem propertyK1_h8_shard0_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 131072 = true := by decide

private theorem propertyK1_h8_shard0_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 196608 = true := by decide

private theorem propertyK1_h8_shard0_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 262144 = true := by decide

private theorem propertyK1_h8_shard0_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 327680 = true := by decide

private theorem propertyK1_h8_shard0_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 393216 = true := by decide

private theorem propertyK1_h8_shard0_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 458752 = true := by decide

private theorem propertyK1_h8_shard0_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 524288 = true := by decide

private theorem propertyK1_h8_shard0_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 589824 = true := by decide

private theorem propertyK1_h8_shard0_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 655360 = true := by decide

private theorem propertyK1_h8_shard0_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 720896 = true := by decide

private theorem propertyK1_h8_shard0_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 786432 = true := by decide

private theorem propertyK1_h8_shard0_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 851968 = true := by decide

private theorem propertyK1_h8_shard0_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 917504 = true := by decide

private theorem propertyK1_h8_shard0_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 983040 = true := by decide

/-- Shard `0` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 7 0 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard0_l0
    propertyK1_h8_shard0_l1) (recAll_step propertyK1_h8_shard0_l2 propertyK1_h8_shard0_l3))
    (recAll_step (recAll_step propertyK1_h8_shard0_l4 propertyK1_h8_shard0_l5) (recAll_step
    propertyK1_h8_shard0_l6 propertyK1_h8_shard0_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard0_l8 propertyK1_h8_shard0_l9) (recAll_step propertyK1_h8_shard0_l10
    propertyK1_h8_shard0_l11)) (recAll_step (recAll_step propertyK1_h8_shard0_l12
    propertyK1_h8_shard0_l13) (recAll_step propertyK1_h8_shard0_l14 propertyK1_h8_shard0_l15))))

private theorem propertyK2_h8_shard0_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 16 0 = true := by decide

private theorem propertyK2_h8_shard0_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 65536 = true := by decide

private theorem propertyK2_h8_shard0_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 131072 = true := by decide

private theorem propertyK2_h8_shard0_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 196608 = true := by decide

private theorem propertyK2_h8_shard0_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 262144 = true := by decide

private theorem propertyK2_h8_shard0_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 327680 = true := by decide

private theorem propertyK2_h8_shard0_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 393216 = true := by decide

private theorem propertyK2_h8_shard0_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 458752 = true := by decide

private theorem propertyK2_h8_shard0_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 524288 = true := by decide

private theorem propertyK2_h8_shard0_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 589824 = true := by decide

private theorem propertyK2_h8_shard0_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 655360 = true := by decide

private theorem propertyK2_h8_shard0_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 720896 = true := by decide

private theorem propertyK2_h8_shard0_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 786432 = true := by decide

private theorem propertyK2_h8_shard0_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 851968 = true := by decide

private theorem propertyK2_h8_shard0_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 917504 = true := by decide

private theorem propertyK2_h8_shard0_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 983040 = true := by decide

/-- Shard `0` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 16 0 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard0_l0
    propertyK2_h8_shard0_l1) (recAll_step propertyK2_h8_shard0_l2 propertyK2_h8_shard0_l3))
    (recAll_step (recAll_step propertyK2_h8_shard0_l4 propertyK2_h8_shard0_l5) (recAll_step
    propertyK2_h8_shard0_l6 propertyK2_h8_shard0_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard0_l8 propertyK2_h8_shard0_l9) (recAll_step propertyK2_h8_shard0_l10
    propertyK2_h8_shard0_l11)) (recAll_step (recAll_step propertyK2_h8_shard0_l12
    propertyK2_h8_shard0_l13) (recAll_step propertyK2_h8_shard0_l14 propertyK2_h8_shard0_l15))))

private theorem card_h8_shard0_l0 :
    recCount (appendixMaskMem 3 470000) 16 8 0 = 6038 := by decide

private theorem card_h8_shard0_l1 :
    recCount (appendixMaskMem 3 470000) 16 7 65536 = 5386 := by decide

private theorem card_h8_shard0_l2 :
    recCount (appendixMaskMem 3 470000) 16 7 131072 = 5363 := by decide

private theorem card_h8_shard0_l3 :
    recCount (appendixMaskMem 3 470000) 16 6 196608 = 3801 := by decide

private theorem card_h8_shard0_l4 :
    recCount (appendixMaskMem 3 470000) 16 7 262144 = 5383 := by decide

private theorem card_h8_shard0_l5 :
    recCount (appendixMaskMem 3 470000) 16 6 327680 = 3804 := by decide

private theorem card_h8_shard0_l6 :
    recCount (appendixMaskMem 3 470000) 16 6 393216 = 3780 := by decide

private theorem card_h8_shard0_l7 :
    recCount (appendixMaskMem 3 470000) 16 5 458752 = 2042 := by decide

private theorem card_h8_shard0_l8 :
    recCount (appendixMaskMem 3 470000) 16 7 524288 = 5404 := by decide

private theorem card_h8_shard0_l9 :
    recCount (appendixMaskMem 3 470000) 16 6 589824 = 3752 := by decide

private theorem card_h8_shard0_l10 :
    recCount (appendixMaskMem 3 470000) 16 6 655360 = 3747 := by decide

private theorem card_h8_shard0_l11 :
    recCount (appendixMaskMem 3 470000) 16 5 720896 = 2109 := by decide

private theorem card_h8_shard0_l12 :
    recCount (appendixMaskMem 3 470000) 16 6 786432 = 3664 := by decide

private theorem card_h8_shard0_l13 :
    recCount (appendixMaskMem 3 470000) 16 5 851968 = 2104 := by decide

private theorem card_h8_shard0_l14 :
    recCount (appendixMaskMem 3 470000) 16 5 917504 = 2049 := by decide

private theorem card_h8_shard0_l15 :
    recCount (appendixMaskMem 3 470000) 16 4 983040 = 857 := by decide

/-- Shard `0` subset count (`59283`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard0 :
    recCount (appendixMaskMem 3 470000) 20 8 0 = 59283 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard0_l0 card_h8_shard0_l1
    rfl) (recCount_step card_h8_shard0_l2 card_h8_shard0_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard0_l4 card_h8_shard0_l5 rfl) (recCount_step card_h8_shard0_l6
    card_h8_shard0_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard0_l8 card_h8_shard0_l9 rfl) (recCount_step card_h8_shard0_l10 card_h8_shard0_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard0_l12 card_h8_shard0_l13 rfl)
    (recCount_step card_h8_shard0_l14 card_h8_shard0_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
