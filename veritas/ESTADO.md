# Estado Veritas — ShantiDraconis/clay-riemann-proof

Calculado por `veritas/veritas_estado.py` a partir de `veritas/hipoteses.json`, `veritas/regras.json` e da varredura dos arquivos `.lean`. **Não edite à mão: rode o script.**

Cada linha é um vetor (pró, contra) em %. V = verdadeiro, F = falso, C = coexistente (erro), N = nada (falta de evidência); V + F + C + N = 100. O percentual mede **certificação**, não probabilidade de ser verdade: só prova no kernel com registro de compilação dá 100. Nada aqui remove hipótese; uma hipótese só sai quando há prova.

A continuação numérica está pausada desde 13/11/2026; nada aqui rodou cálculo novo. Último CI verde registrado: execução 43401888535 (main 1b6b252). O main atual tem 58 commits depois disso e as últimas execuções do workflow Lean falham em 3–4 s (falha de infraestrutura, não de prova); os graus 100 valem para o que já estava em 1b6b252. Hipóteses de janela: 43 da continuação + PlattTrudgian2021 + JanelaArb2026 = 45.

## Resumo

- itens: 55 (0 só da varredura, sem evidência registrada)
- FALSO (booleano): 1
- nada: 6
- verdadeiro parcial: 48

## Itens

| id | tipo | V | F | C | N | classe | cota / forma corrigida | remoção |
|---|---|---|---|---|---|---|---|---|
| `PlattTrudgian2021` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | \|Im\| ≤ 3 000 175 332 800 | formalizar a verificação publicada (fora de alcance hoje) |
| `JanelaArb2026` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 175 332 800, 3 000 175 342 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 175 342 471, 3 000 175 822 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026b` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 175 822 471, 3 000 177 742 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026c` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 177 742 471, 3 000 180 142 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026d` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 180 142 471, 3 000 181 222 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026e` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 181 222 471, 3 000 181 942 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026f` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 181 942 471, 3 000 182 662 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026g` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 182 662 471, 3 000 183 382 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026h` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 183 382 471, 3 000 184 102 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026i` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 184 102 471, 3 000 184 822 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026j` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 184 822 471, 3 000 185 542 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026k` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 185 542 471, 3 000 186 262 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026l` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 186 262 471, 3 000 186 982 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026m` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 186 982 471, 3 000 187 702 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026n` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 187 702 471, 3 000 188 422 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026o` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 188 422 471, 3 000 189 142 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026p` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 189 142 471, 3 000 189 862 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026q` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 189 862 471, 3 000 190 582 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026r` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 190 582 471, 3 000 191 302 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026s` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 191 302 471, 3 000 192 022 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026t` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 192 022 471, 3 000 192 742 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026u` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 192 742 471, 3 000 193 462 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026v` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 193 462 471, 3 000 194 182 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026w` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 194 182 471, 3 000 194 902 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026x` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 194 902 471, 3 000 195 622 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026y` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 195 622 471, 3 000 196 342 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026z` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 196 342 471, 3 000 197 062 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026aa` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 197 062 471, 3 000 197 782 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ab` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 197 782 471, 3 000 198 502 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ac` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 198 502 471, 3 000 199 222 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ad` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 199 222 471, 3 000 199 942 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ae` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 199 942 471, 3 000 200 662 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026af` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 200 662 471, 3 000 201 382 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ag` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 201 382 471, 3 000 202 102 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ah` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 202 102 471, 3 000 202 822 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ai` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 202 822 471, 3 000 203 542 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026aj` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 203 542 471, 3 000 204 262 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ak` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 204 262 471, 3 000 204 982 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026al` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 204 982 471, 3 000 205 702 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026am` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 205 702 471, 3 000 206 422 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026an` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 206 422 471, 3 000 207 142 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ao` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 207 142 471, 3 000 207 862 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026ap` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 207 862 471, 3 000 208 582 471] | checar o certificado Arb dentro do Lean |
| `JanelaContinuacao2026aq` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial | Im ∈ [3 000 208 582 471, 3 000 209 302 471] | checar o certificado Arb dentro do Lean |
| `RHateZ_3000209302471` | teorema condicional no kernel | 50 | 0 | 0 | 50 | verdadeiro parcial | RH com cota: \|Im\| ≤ 3 000 209 302 471 | as 45 hipóteses saem quando os certificados Arb forem checados no kernel; aí este item vira VERDADEIRO (booleano) sem hipóteses |
| `RH_acima_da_cota` | resíduo | 0 | 0 | 0 | 100 | nada |  | é o que resta de RH; aberto |
| `Target` | enunciado oficial | 0 | 0 | 0 | 100 | nada |  | OPEN_MATH = true |
| `clay_como_proposto` | enunciado refutado no kernel | 0 | 100 | 0 | 0 | FALSO (booleano) |  | o alvo correto é o RiemannHypothesis da Mathlib |
| `CriterioDeLi` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial |  | formalizar o critério |
| `PositividadeDeLi` | hipótese nomeada (def Prop) | 0 | 0 | 0 | 100 | nada | verificável para cada n finito | aberto (equivale a RH) |
| `RH_iff_Lambda` | hipótese nomeada (def Prop) | 50 | 0 | 0 | 50 | verdadeiro parcial |  | formalizar |
| `Lambda_le_0` | resíduo | 0 | 0 | 0 | 100 | nada | Λ ≥ 0 (Rodgers–Tao 2020) e Λ ≤ 0,2 (Platt–Trudgian 2021): Λ ≤ 0 equivale a Λ = 0 | aberto (equivale a RH) |
| `target_de_li` | teorema condicional no kernel | 0 | 0 | 0 | 100 | nada |  |  |
| `target_de_dbn` | teorema condicional no kernel | 0 | 0 | 0 | 100 | nada |  |  |

## Evidências

### `PlattTrudgian2021`

Local: `ClayRiemannProof/FiniteWorlds.lean` `PlattTrudgian2021`

Enunciado: RHateZ 3000175332800

- pro 50 (literatura): Platt e Trudgian, Bull. LMS 2021: todos os zeros com 0 < Im ≤ 3 000 175 332 800 estão na reta

### `JanelaArb2026`

Local: `ClayRiemannProof/PrimeiroFora.lean` `JanelaArb2026`

Enunciado: JanelaNaReta 3000175332800 3000175342471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, contagem de Turing; ver VALORES_FIXADOS.md (rodada 0)

### `JanelaContinuacao2026`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026`

Enunciado: JanelaNaReta 3000175342471 3000175822471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026b`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026b`

Enunciado: JanelaNaReta 3000175822471 3000177742471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026c`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026c`

Enunciado: JanelaNaReta 3000177742471 3000180142471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026d`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026d`

Enunciado: JanelaNaReta 3000180142471 3000181222471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026e`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026e`

Enunciado: JanelaNaReta 3000181222471 3000181942471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026f`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026f`

Enunciado: JanelaNaReta 3000181942471 3000182662471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026g`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026g`

Enunciado: JanelaNaReta 3000182662471 3000183382471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026h`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026h`

Enunciado: JanelaNaReta 3000183382471 3000184102471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026i`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026i`

Enunciado: JanelaNaReta 3000184102471 3000184822471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026j`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026j`

Enunciado: JanelaNaReta 3000184822471 3000185542471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026k`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026k`

Enunciado: JanelaNaReta 3000185542471 3000186262471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026l`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026l`

Enunciado: JanelaNaReta 3000186262471 3000186982471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026m`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026m`

Enunciado: JanelaNaReta 3000186982471 3000187702471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026n`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026n`

Enunciado: JanelaNaReta 3000187702471 3000188422471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026o`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026o`

Enunciado: JanelaNaReta 3000188422471 3000189142471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026p`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026p`

Enunciado: JanelaNaReta 3000189142471 3000189862471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026q`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026q`

Enunciado: JanelaNaReta 3000189862471 3000190582471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026r`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026r`

Enunciado: JanelaNaReta 3000190582471 3000191302471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026s`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026s`

Enunciado: JanelaNaReta 3000191302471 3000192022471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026t`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026t`

Enunciado: JanelaNaReta 3000192022471 3000192742471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026u`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026u`

Enunciado: JanelaNaReta 3000192742471 3000193462471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026v`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026v`

Enunciado: JanelaNaReta 3000193462471 3000194182471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026w`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026w`

Enunciado: JanelaNaReta 3000194182471 3000194902471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026x`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026x`

Enunciado: JanelaNaReta 3000194902471 3000195622471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026y`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026y`

Enunciado: JanelaNaReta 3000195622471 3000196342471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026z`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026z`

Enunciado: JanelaNaReta 3000196342471 3000197062471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026aa`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026aa`

Enunciado: JanelaNaReta 3000197062471 3000197782471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ab`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ab`

Enunciado: JanelaNaReta 3000197782471 3000198502471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ac`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ac`

Enunciado: JanelaNaReta 3000198502471 3000199222471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ad`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ad`

Enunciado: JanelaNaReta 3000199222471 3000199942471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ae`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ae`

Enunciado: JanelaNaReta 3000199942471 3000200662471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026af`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026af`

Enunciado: JanelaNaReta 3000200662471 3000201382471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ag`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ag`

Enunciado: JanelaNaReta 3000201382471 3000202102471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ah`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ah`

Enunciado: JanelaNaReta 3000202102471 3000202822471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ai`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ai`

Enunciado: JanelaNaReta 3000202822471 3000203542471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026aj`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026aj`

Enunciado: JanelaNaReta 3000203542471 3000204262471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ak`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ak`

Enunciado: JanelaNaReta 3000204262471 3000204982471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026al`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026al`

Enunciado: JanelaNaReta 3000204982471 3000205702471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026am`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026am`

Enunciado: JanelaNaReta 3000205702471 3000206422471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026an`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026an`

Enunciado: JanelaNaReta 3000206422471 3000207142471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ao`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ao`

Enunciado: JanelaNaReta 3000207142471 3000207862471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026ap`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026ap`

Enunciado: JanelaNaReta 3000207862471 3000208582471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `JanelaContinuacao2026aq`

Local: `ClayRiemannProof/Continuacao.lean` `JanelaContinuacao2026aq`

Enunciado: JanelaNaReta 3000208582471 3000209302471

- pro 50 (verificacao_intervalar): FLINT 3 / Arb, 256 bits, déficit 0 na colagem; execuções em VALORES_FIXADOS.md

### `RHateZ_3000209302471`

Local: `ClayRiemannProof/Continuacao.lean` `rhAteZ_continuacao43`

Enunciado: (45 hipóteses nomeadas) → RHateZ 3000209302471

Depende de (∧): `PlattTrudgian2021`, `JanelaArb2026`, `JanelaContinuacao2026`, `JanelaContinuacao2026b`, `JanelaContinuacao2026c`, `JanelaContinuacao2026d`, `JanelaContinuacao2026e`, `JanelaContinuacao2026f`, `JanelaContinuacao2026g`, `JanelaContinuacao2026h`, `JanelaContinuacao2026i`, `JanelaContinuacao2026j`, `JanelaContinuacao2026k`, `JanelaContinuacao2026l`, `JanelaContinuacao2026m`, `JanelaContinuacao2026n`, `JanelaContinuacao2026o`, `JanelaContinuacao2026p`, `JanelaContinuacao2026q`, `JanelaContinuacao2026r`, `JanelaContinuacao2026s`, `JanelaContinuacao2026t`, `JanelaContinuacao2026u`, `JanelaContinuacao2026v`, `JanelaContinuacao2026w`, `JanelaContinuacao2026x`, `JanelaContinuacao2026y`, `JanelaContinuacao2026z`, `JanelaContinuacao2026aa`, `JanelaContinuacao2026ab`, `JanelaContinuacao2026ac`, `JanelaContinuacao2026ad`, `JanelaContinuacao2026ae`, `JanelaContinuacao2026af`, `JanelaContinuacao2026ag`, `JanelaContinuacao2026ah`, `JanelaContinuacao2026ai`, `JanelaContinuacao2026aj`, `JanelaContinuacao2026ak`, `JanelaContinuacao2026al`, `JanelaContinuacao2026am`, `JanelaContinuacao2026an`, `JanelaContinuacao2026ao`, `JanelaContinuacao2026ap`, `JanelaContinuacao2026aq`; vetor próprio (100, 0) → vetor da cadeia (50, 0)

- pro 100 (prova_kernel_ci): a implicação: CI Lean 43401888535 verde (main 1b6b252), axiomas [propext, Classical.choice, Quot.sound], guarda em Audit.lean

### `Target`

Local: `ClayRiemannProof/Main.lean` `Target`

Enunciado: RiemannHypothesis (Mathlib)

Depende de (∧): `RHateZ_3000209302471`, `RH_acima_da_cota`; vetor próprio (50, 0) → vetor da cadeia (0, 0)

- pro 50 (argumento_escrito): Target ⟸ RHateZ(T) ∧ resíduo acima de T (separação por altura)

### `clay_como_proposto`

Local: `ClayRiemannProof/Fronteira/Clay.lean` `clay_como_proposto_falso`

Enunciado: ∀ ρ, ζ ρ = 0 → Re ρ = ½ (sem excluir zeros triviais)

- contra 100 (contraexemplo_kernel): ζ(−2) = 0 e Re(−2) = −2; arquivo inalterado desde 27d4f51 (02/11), dentro do build verde de 1b6b252

### `CriterioDeLi`

Local: `ClayRiemannProof/Fronteira/Li.lean` `CriterioDeLi`

Enunciado: RH ⟺ λ_n ≥ 0 para todo n ≥ 1

- pro 50 (literatura): Li 1997; Bombieri–Lagarias 1999

### `RH_iff_Lambda`

Local: `ClayRiemannProof/Fronteira/Ht.lean` `RH_iff_Lambda`

Enunciado: RH ⟺ Λ ≤ 0

- pro 50 (literatura): de Bruijn 1950; Newman 1976

### `target_de_li`

Local: `ClayRiemannProof/Fronteira/Clay.lean` `target_de_li`

Enunciado: CriterioDeLi → PositividadeDeLi → Target

Depende de (∧): `CriterioDeLi`, `PositividadeDeLi`; vetor próprio (100, 0) → vetor da cadeia (0, 0)

- pro 100 (prova_kernel_ci): build verde de 1b6b252

### `target_de_dbn`

Local: `ClayRiemannProof/Fronteira/Clay.lean` `target_de_dbn`

Enunciado: RH_iff_Lambda → Λ ≤ 0 → Target

Depende de (∧): `RH_iff_Lambda`, `Lambda_le_0`; vetor próprio (100, 0) → vetor da cadeia (0, 0)

- pro 100 (prova_kernel_ci): build verde de 1b6b252

## Regras

| evidência | grau | significado |
|---|---|---|
| `prova_kernel_ci` | 100 | prova aceita pelo kernel do Lean, com registro de compilação (CI ou certificado do portão), só axiomas padrão |
| `prova_kernel_local` | 50 | prova aceita pelo kernel só em build local, ainda não reproduzida |
| `prova_explicita_nao_compilada` | 50 | termo de prova escrito, sem sorry, que ainda não passou pelo kernel |
| `teorema_mathlib` | 50 | o enunciado (ou um equivalente direto) já é teorema da Mathlib, mas não está ligado aqui |
| `literatura` | 50 | resultado publicado e aceito, não formalizado |
| `verificacao_intervalar` | 50 | verificação numérica rigorosa (aritmética intervalar) fora do kernel; vale só até a cota |
| `contraexemplo_explicito` | 50 | contraexemplo concreto escrito, ainda não checado no kernel |
| `contraexemplo_kernel` | 100 | refutação aceita pelo kernel com registro de compilação |
| `inconsistencia_explicita` | 50 | derivação de False a partir dos axiomas do arquivo, escrita e não checada no kernel; a teoria do arquivo fica coexistente |
| `argumento_escrito` | 50 | argumento matemático completo escrito em prosa, não formalizado |
| `contraexemplo_kernel_local` | 50 | refutação aceita pelo kernel só em build local, ainda não reproduzida em CI |
| `inconsistencia_kernel_local` | 50 | derivação de False aceita pelo kernel só em build local; a teoria do arquivo fica coexistente |
| `nenhuma` | 0 | sem evidência registrada |
