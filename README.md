# Topos-IA: formalización en Lean 4

Jorge Navani Bautista Serrano, investigador independiente.

Una red neuronal es un grafo acíclico de capas. Siguiendo a Belfiore–Bennequin, el grafo define un **sitio** y un
**topos** (`Sh(X)`). Aquí la red con sus pesos **funciona** como una pregavilla sobre ese sitio. Los datos que
recorren la red forman un cono sobre ella, y de ese único objeto se demuestran:

* **la lógica**: qué proposiciones decide cada capa;
* **la información**: cuánta entropía e información mutua tiene cada capa;
* **la simetría**: qué decide una capa invariante;
* **el aprendizaje**: la lógica como pérdida diferenciable.

El teorema que lo reúne todo es `Γ.topos_ia` en `ToposIA/Main.lean`.

Ver [ANALISIS.md](ANALISIS.md) para tres cosas: qué estaba mal en la versión anterior, el diseño nuevo y sus límites.

## Compilar y verificar

```sh
./build.sh      # compila, prohíbe sorry/axiomas, audita axiomas, re-verifica con leanchecker
```

Requiere Lean 4.33.1 (elan) y Mathlib `0df444a3`. Las dependencias se obtienen con `lake exe cache get`.

## Mapa de módulos

| Módulo | Contenido |
|---|---|
| `Site` | el sitio `(C, J)` de bifurcaciones, `Sh(C,J) ≃ Sh(X)`, Teorema 1.2 |
| `Errata` | erratas de BB §1 |
| `Generation`, `NetGeneration` | `J` es la topología generada por las bifurcaciones (Caramello–Lafforgue) |
| `Backprop`, `Functioning` | pregavilla de funcionamiento `X^w`; secciones globales = pasos hacia adelante |
| `Data` | observables `obs` (cono sobre `X^w`) y estados `states` |
| `Graded`, `DoubleNeg`, `Logic` | lógica de la red: decidir, verdad graduada, sombra clásica |
| `Entropy`, `VigneauxSite`, `Conditioning`, `Information` | entropía, información mutua, clase de información |
| `Invariance`, `Symmetry` | simetría de grupos e invariancia de lo decidido |
| `QLL`, `LSEEntropy`, `VJP`, `Learning` | lógica cuantitativa, pérdida, retropropagación |
| `Main` | el teorema `topos_ia` |
