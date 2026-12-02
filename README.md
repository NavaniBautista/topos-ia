# Topos-IA: formalización en Lean 4

Jorge Navani Bautista Serrano, investigador independiente.

Una red neuronal es un grafo acíclico de capas. Siguiendo a Belfiore–Bennequin (con sus errores del §1 corregidos y
demostrados), el grafo define un **sitio** y un **topos**. La red con sus pesos **funciona** como una pregavilla
sobre ese sitio, y los datos que la recorren forman un cono sobre ella. De ese único objeto se demuestra lo
siguiente:

* **pegado:** en cada fusión, lo que sabe la tang es lo que saben sus puntas juntas;
* **el estado de una capa es su actividad**, y la retropropagación deriva una sección global;
* **lógica interna:** "existe un estado mezclado" es un subobjeto, y su valor de verdad es el conjunto de capas que
  no deciden;
* **lógica e información** a lo largo de la red;
* **simetría** en redes equivariantes;
* **una pérdida suave** cuyo límite es "la capa decide `P`".

Un ejemplo concreto, con ruido como entrada, muestra que estos teoremas no son vacíos. El teorema que reúne todo es
`Γ.topos_ia` (`ToposIA/Main.lean`).

Ver [ANALISIS.md](ANALISIS.md) para tres cosas: los errores corregidos, la tabla de resultados y lo que **no** está
demostrado. El plan está en [PLAN.md](PLAN.md).

## Compilar y verificar

```sh
lake exe cache get
./build.sh                    # compila con los linters de Mathlib (advertencia = error), prohíbe
                              # sorry/axiomas, audita axiomas, re-verifica con leanchecker y
                              # comprueba que cada nombre citado en la documentación exista
python3 scripts/mutation.py   # (lento) pruebas de mutación: romper definiciones clave debe fallar
```

Requiere Lean 4.33.1 (elan) y Mathlib `0df444a3`.

## Mapa de módulos

| Módulo | Contenido |
|---|---|
| `Site`, `Errata` | sitio `(C, J)`, `Sh(C,J) ≃ Sh(X)`, Thm 1.2; errores de BB §1 (incluido el producto en la tang) |
| `Generation`, `NetGeneration` | `J` es la topología generada por las bifurcaciones |
| `Backprop`, `Functioning` | pregavilla de funcionamiento `X^w`; secciones globales = pasos hacia adelante |
| `Data` | observables (cono sobre `X^w`) y estados |
| `Gluing` | estados, entropía e información en las fusiones |
| `Graded`, `DoubleNeg`, `Logic`, `Internal` | decidir, verdad graduada, subobjetos y valores de verdad del topos |
| `Entropy`, `VigneauxSite`, `Conditioning`, `Information` | entropía, información mutua, regla de la cadena |
| `Bridge` | lógica ↔ información: decidir `P` ⇒ información completa sobre `P` |
| `Invariance`, `Symmetry` | redes equivariantes |
| `QLL`, `Learning`, `Trainable` | lógica cuantitativa, átomos suaves; pérdida `C^m` en los pesos de la red |
| `Star` | la gavilla de actividad en `A★`: pegado explícito de las puntas; `S(A) → S(A★)` inyectiva, no sobreyectiva |
| `Examples` | red `dato xor ruido` (decidido, perdido, recuperado; sinergia; falla el tercero excluido) y red `tn` (la tang no es el límite) |
| `Main` | el teorema `topos_ia` |

## Licencia

Copyright (C) 2026 Jorge Navani Bautista Serrano.

Este programa es software libre: puede redistribuirlo y/o modificarlo bajo los términos de la
**Licencia Pública General de GNU** publicada por la Free Software Foundation, ya sea la versión 3 de
la Licencia o (a su elección) cualquier versión posterior (**GPL-3.0-or-later**).

Este programa se distribuye con la esperanza de que sea útil, pero SIN NINGUNA GARANTÍA; ni siquiera
la garantía implícita de COMERCIABILIDAD o IDONEIDAD PARA UN PROPÓSITO PARTICULAR. Vea el texto
completo en [LICENSE](LICENSE) (versión oficial en inglés).
