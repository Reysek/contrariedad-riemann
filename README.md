# Un esqueleto formal en Lean 4 para la reducción de la Hipótesis de Riemann: pesos de repliegue, cotas explícitas y la interfaz lógica para el trabajo de Alpöge

Edwin M. Acosta A. (Reysek Acosta), 2026-12-03.

## Lo que se busca

Un esqueleto formal en Lean de la reducción de la hipótesis de Riemann, como traducción del trabajo de Levent Alpöge al lenguaje de la Contrariedad: cotas explícitas para ψ(X) con un peso de repliegue, y el ensamblaje lógico de la dirección difícil, con cada hipótesis aislada en su lugar. No es una demostración de la hipótesis de Riemann.

## Herramientas

Lean 4.36.0 con Mathlib v4.36.0. Se verifica con `lake env lean Puentes3.lean`.

## El desarrollo

El operador de repliegue es κ(a) = a / (1 + |a|). El peso es w_m(n;X) = κ(m·log(X/n)/log X) y la suma levantada es ASK_m(X) = Σ Λ(n)·w_m(n;X), con ψ(X) = Σ_{n≤X} Λ(n).

Puente débil, sin hipótesis: |ψ(X) − ASK_m(X)| ≤ X·log X, en dos zonas.

Puente fino, condicional a una sola hipótesis, AVG (Chebyshev por intervalos, 4·(y₂−y₁) + 12·log X): |ψ(X) − ASK_m(X)| ≤ (52·(log₂m+2)+14)·X·log X/m. DYADIC se demuestra a partir de AVG (constante 52).

La dirección difícil: con DIV, con el movimiento de la ventana y con DIV en el mundo hipotético, un cero fuera de la línea es imposible (`no_offline_zero_of_DIV`, por la desigualdad triangular). Q_m y la equivalencia de Weil no están formalizados: necesitan la fórmula explícita, que no está en Mathlib.

El error total es E(m) ≈ C(m)·X·log X/m + m, con C(m) = 52·log₂m+118. El óptimo de m es el punto fijo m ≈ √(C(m)·X·log X).

## Códigos

- `Puentes.lean` — Puentes 1, 2 y 3 débil.
- `Puentes3.lean` — El archivo completo: lo anterior más el puente fino y la dirección difícil.
- `lakefile.lean`, `lean-toolchain` — Proyecto mínimo con Mathlib v4.36.0.
