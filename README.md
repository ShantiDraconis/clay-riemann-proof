# Executor alternativo de verificação do kernel do M-Core

Branch órfã, sem relação com o `main` deste repositório. O GitHub Actions do `ShantiDraconis/M-Core`
falha em `startup_failure` (0 jobs) desde 27/12/2026; aqui o mesmo build roda num runner público gratuito.

`alvo.txt`: linha 1 = commit do M-Core; linha 2 = módulos Lean. O workflow compila com o cache da
Mathlib (`lake exe cache get`), roda `#print axioms` (via `lake env lean`) e `leanchecker`, e grava
os logs em `resultados/<data>-<commit>/` nesta branch.
