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
# Finite Witness Shard `4` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `4` (`highMask 20 S = 4194304`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard4`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard4`
- `Papers.arxiv_2604_24412.card_h8_shard4`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard4_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 6 4194304 = true := by decide

private theorem propertyK1_h8_shard4_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 4259840 = true := by decide

private theorem propertyK1_h8_shard4_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 4325376 = true := by decide

private theorem propertyK1_h8_shard4_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 4390912 = true := by decide

private theorem propertyK1_h8_shard4_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 4456448 = true := by decide

private theorem propertyK1_h8_shard4_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 4521984 = true := by decide

private theorem propertyK1_h8_shard4_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 4587520 = true := by decide

private theorem propertyK1_h8_shard4_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 4653056 = true := by decide

private theorem propertyK1_h8_shard4_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 4718592 = true := by decide

private theorem propertyK1_h8_shard4_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 4784128 = true := by decide

private theorem propertyK1_h8_shard4_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 4849664 = true := by decide

private theorem propertyK1_h8_shard4_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 4915200 = true := by decide

private theorem propertyK1_h8_shard4_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 4980736 = true := by decide

private theorem propertyK1_h8_shard4_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5046272 = true := by decide

private theorem propertyK1_h8_shard4_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 5111808 = true := by decide

private theorem propertyK1_h8_shard4_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 5177344 = true := by decide

/-- Shard `4` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 6 4194304 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard4_l0
    propertyK1_h8_shard4_l1) (recAll_step propertyK1_h8_shard4_l2 propertyK1_h8_shard4_l3))
    (recAll_step (recAll_step propertyK1_h8_shard4_l4 propertyK1_h8_shard4_l5) (recAll_step
    propertyK1_h8_shard4_l6 propertyK1_h8_shard4_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard4_l8 propertyK1_h8_shard4_l9) (recAll_step propertyK1_h8_shard4_l10
    propertyK1_h8_shard4_l11)) (recAll_step (recAll_step propertyK1_h8_shard4_l12
    propertyK1_h8_shard4_l13) (recAll_step propertyK1_h8_shard4_l14 propertyK1_h8_shard4_l15))))

private theorem propertyK2_h8_shard4_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 15 4194304 = true := by decide

private theorem propertyK2_h8_shard4_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 4259840 = true := by decide

private theorem propertyK2_h8_shard4_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 4325376 = true := by decide

private theorem propertyK2_h8_shard4_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 4390912 = true := by decide

private theorem propertyK2_h8_shard4_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 4456448 = true := by decide

private theorem propertyK2_h8_shard4_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 4521984 = true := by decide

private theorem propertyK2_h8_shard4_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 4587520 = true := by decide

private theorem propertyK2_h8_shard4_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 4653056 = true := by decide

private theorem propertyK2_h8_shard4_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 14 4718592 = true := by decide

private theorem propertyK2_h8_shard4_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 4784128 = true := by decide

private theorem propertyK2_h8_shard4_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 4849664 = true := by decide

private theorem propertyK2_h8_shard4_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 4915200 = true := by decide

private theorem propertyK2_h8_shard4_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 13 4980736 = true := by decide

private theorem propertyK2_h8_shard4_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 5046272 = true := by decide

private theorem propertyK2_h8_shard4_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 12 5111808 = true := by decide

private theorem propertyK2_h8_shard4_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 16 11 5177344 = true := by decide

/-- Shard `4` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 15 4194304 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard4_l0
    propertyK2_h8_shard4_l1) (recAll_step propertyK2_h8_shard4_l2 propertyK2_h8_shard4_l3))
    (recAll_step (recAll_step propertyK2_h8_shard4_l4 propertyK2_h8_shard4_l5) (recAll_step
    propertyK2_h8_shard4_l6 propertyK2_h8_shard4_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard4_l8 propertyK2_h8_shard4_l9) (recAll_step propertyK2_h8_shard4_l10
    propertyK2_h8_shard4_l11)) (recAll_step (recAll_step propertyK2_h8_shard4_l12
    propertyK2_h8_shard4_l13) (recAll_step propertyK2_h8_shard4_l14 propertyK2_h8_shard4_l15))))

private theorem card_h8_shard4_l0 :
    recCount (appendixMaskMem 3 470000) 16 7 4194304 = 5294 := by decide

private theorem card_h8_shard4_l1 :
    recCount (appendixMaskMem 3 470000) 16 6 4259840 = 3812 := by decide

private theorem card_h8_shard4_l2 :
    recCount (appendixMaskMem 3 470000) 16 6 4325376 = 3786 := by decide

private theorem card_h8_shard4_l3 :
    recCount (appendixMaskMem 3 470000) 16 5 4390912 = 2088 := by decide

private theorem card_h8_shard4_l4 :
    recCount (appendixMaskMem 3 470000) 16 6 4456448 = 3755 := by decide

private theorem card_h8_shard4_l5 :
    recCount (appendixMaskMem 3 470000) 16 5 4521984 = 2063 := by decide

private theorem card_h8_shard4_l6 :
    recCount (appendixMaskMem 3 470000) 16 5 4587520 = 2044 := by decide

private theorem card_h8_shard4_l7 :
    recCount (appendixMaskMem 3 470000) 16 4 4653056 = 858 := by decide

private theorem card_h8_shard4_l8 :
    recCount (appendixMaskMem 3 470000) 16 6 4718592 = 3775 := by decide

private theorem card_h8_shard4_l9 :
    recCount (appendixMaskMem 3 470000) 16 5 4784128 = 2045 := by decide

private theorem card_h8_shard4_l10 :
    recCount (appendixMaskMem 3 470000) 16 5 4849664 = 2038 := by decide

private theorem card_h8_shard4_l11 :
    recCount (appendixMaskMem 3 470000) 16 4 4915200 = 854 := by decide

private theorem card_h8_shard4_l12 :
    recCount (appendixMaskMem 3 470000) 16 5 4980736 = 2044 := by decide

private theorem card_h8_shard4_l13 :
    recCount (appendixMaskMem 3 470000) 16 4 5046272 = 844 := by decide

private theorem card_h8_shard4_l14 :
    recCount (appendixMaskMem 3 470000) 16 4 5111808 = 827 := by decide

private theorem card_h8_shard4_l15 :
    recCount (appendixMaskMem 3 470000) 16 3 5177344 = 258 := by decide

/-- Shard `4` subset count (`36385`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard4 :
    recCount (appendixMaskMem 3 470000) 20 7 4194304 = 36385 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard4_l0 card_h8_shard4_l1
    rfl) (recCount_step card_h8_shard4_l2 card_h8_shard4_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard4_l4 card_h8_shard4_l5 rfl) (recCount_step card_h8_shard4_l6
    card_h8_shard4_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard4_l8 card_h8_shard4_l9 rfl) (recCount_step card_h8_shard4_l10 card_h8_shard4_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard4_l12 card_h8_shard4_l13 rfl)
    (recCount_step card_h8_shard4_l14 card_h8_shard4_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
