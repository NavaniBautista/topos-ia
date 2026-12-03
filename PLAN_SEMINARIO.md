# Plan: de "verificado" a "listo para un seminario"

Jorge Navani Bautista Serrano. 2 de diciembre de 2026. Parte de `2d59f0b` y de los hallazgos H-01…H-22 de
[docs/historia/AUDITORIA_FINAL.md](docs/historia/AUDITORIA_FINAL.md).

**Meta.** Un seminario de unas diez sesiones con dos garantías:
* cada afirmación que se haga frente al grupo tiene un teorema en Lean que dice **exactamente** eso;
* un participante puede instalar, leer y hacer los ejercicios sin el autor al lado.

**Tres reglas.**
1. **Primero verdadero, después bonito.** Se corrige primero lo que se dice, luego el código y al final la
   presentación.
2. **Cortar antes que añadir.** Lo que no sirva a una sesión se archiva o pasa a apéndice. Sólo se demuestra algo
   nuevo si arregla un relato (H-02, H-09) o si es el objeto central del seminario (H-01).
3. **Humano.** Cada resultado que se presente tiene cuatro capas:
   * la intuición, con un dibujo;
   * el enunciado matemático;
   * el enunciado en Lean;
   * un recuadro con **lo que NO dice**.

---

## S0. Decisiones del autor (antes de tocar nada)

| # | Decisión | Opciones | Recomendación |
|---|---|---|---|
| D1 | Público | matemáticos / gente de ML / mixto | mixto. Prerrequisitos: álgebra lineal y órdenes parciales; no hace falta saber topos |
| D2 | Idioma | notas en español y Lean en inglés / todo en inglés | notas en español con glosario español-inglés; docstrings en inglés |
| D3 | Formato | número de sesiones y duración | 10 sesiones de 90 min: núcleo 1–4, temas 5–9, cierre 10 |
| D4 | Publicación | privado / público antes de la sesión 1 | público antes de la sesión 1, con un tag. **Sólo con tu OK explícito** |
| D5 | Pérdida de aprendizaje | arreglar QLL (H-09) / sustituirla por H(P ∣ estados suaves) / ambas | arreglar QLL, que es barato, y dejar H(P ∣ ·) como ejercicio |
| D6 | Empaquetar la red y los datos en estructuras (H-06) | sí / no | sí: cambia todos los enunciados, pero es lo que los vuelve legibles |
| D7 | El nombre `Γ` | conservarlo / cambiarlo a algo como Network | conservar `Γ`, que es la notación del artículo, y renombrar sólo los choques (H-07) |
| D8 | Diapositivas | Markdown / Beamer / ninguna | notas en Markdown (una sola fuente, PDF con pandoc) y Lean en vivo |

**Punto de control:** tú respondes D1–D8. Sin esas respuestas, uso las recomendaciones.

## S1. Demoler el relato falso

| # | Tarea | Hallazgo | Criterio de terminado |
|---|---|---|---|
| S1.1 | Reescribir "decidido, perdido y recuperado" como "la fusión destruye lo que la tang (antes de la fusión) sabía". Añadir el teorema "la tang de `xn` decide toda proposición" (la sonda 1) y renombrar information_lost_and_recovered | H-02 | ningún texto contradice `mutualInfo_monotone`; README, ANALISIS y `Main` alineados |
| S1.2 | Demostrar en `DoubleNeg` el tercero excluido para cualquier poset con `x < y` (la sonda 3); `xn` queda como ilustración | H-03 | lema general y docstring corregido |
| S1.3 | Dar a `network_entropy_class_ne_zero` un titular honesto: "la mitad fácil, los cobordes se anulan" | H-12 | ningún titular sin calificar |
| S1.4 | Escribir "paso de negación de la prueba del Lema 3.2" en lugar de "Lema 3.2" (docstrings; también los nombres si D6) | H-16 | cotejado con BB p. 52 |
| S1.5 | Novedades y atribuciones: el "new rate" de QLL, la hipótesis de C–L, la Cor III.3.2, "Thm 2.1" y el tono ("imprecisiones") | H-17, H-18, H-19 | cada "nuevo" queda justificado o se borra |
| S1.6 | Que el docstring de `topos_ia` diga exactamente lo que contiene la conjunción | H-08 | — |
| S1.7 | Reportar las metas incumplidas de PLAN_REVISION; añadir a Sanity los testigos de las hipótesis de diferenciabilidad de `lemma_1_1`, `backprop` y `decided_invariant` | H-20 | — |

**Entregable:** commit "S1: el relato dice la verdad", con `scripts/verify.sh` en verde.

## S2. Las pocas matemáticas que el relato necesita

| # | Resultado | Por qué | Esfuerzo |
|---|---|---|---|
| S2.1 | **Lo que decide un punto es una subálgebra booleana de 𝒫(Ω), monótona en X**: una pregavilla de álgebras booleanas, a la par de `Invariance.invariantSets` | H-01: el objeto central del seminario en una frase | bajo |
| S2.2 | **QLL arreglada**: átomos desplazados (mezcla − 1/2); LSE plano por asociatividad, con error a lo más log k/p; conjunción n-aria sin átomo arbitrario. **Teorema del signo**: si p > 2·log k, entonces pérdida < 0 si y sólo si `y` decide `P`. Se borra `scripts/AuditProbes.lean` | H-09, H-15 | medio |
| S2.3 | Si D5 lo pide: la pérdida H(P ∣ estados suaves), que es suave en los pesos y vale 0 si y sólo si `y` decide `P` (con ley de soporte completo) | H-09, alternativa | medio |
| S2.4 | Opcional: transferir los valores de verdad de PSh(X) a Sh(C,J) por `cor_1` | H-01 (ANALISIS §5b) | medio |
| S2.5 | Opcional: el adjunto, es decir el gradiente como VJP (retropropagación propiamente dicha) | H-11 | medio |

**Fuera de alcance, y así se dirá en el seminario:**
* la mitad difícil de Vigneaux (H¹ generado por H);
* Ω infinito;
* la convergencia del entrenamiento;
* el paso de softmax a asignación dura;
* los stacks de BB §2–3.

Son proyectos para participantes, no promesas.

## S3. Código que se pueda leer

| # | Tarea | Hallazgo |
|---|---|---|
| S3.1 | Imports: `Bridge`, `Symmetry` y `Examples` pasan a importar `ToposIA.Logic`; verify.sh comprueba que los imports entre módulos propios sean mínimos | H-04 |
| S3.2 | Partir `Star`: la parte general va antes de los ejemplos. Ejemplos en `ToposIA/Examples/`, un archivo por red (residual, XOR, tn) | H-05 |
| S3.3 | Renombrar los choques: la relación de aristas de Γ̄, el grupo de `Invariance`, la entropía frente a los grupos. Tabla de renombres en CAMBIOS | H-07 |
| S3.4 | (D6) Estructuras para la red y los datos; reescritura mecánica. V1 se recongela con una tabla de nombres viejos → nuevos, en una rama propia | H-06 |
| S3.5 | Pruebas humanas en todo teorema que se muestre en el seminario (empezando por `Hs_antitone`) | H-08 |
| S3.6 | CI en GitHub Actions (build + verify) lista, sin publicar | H-21 |

**Criterios:**
* verify.sh en verde, mutación ≥ 95 % y oráculo en verde;
* ningún enunciado que se muestre en el seminario pasa de tres líneas.

## S4. Lo humano: documentos

| # | Documento | Contenido |
|---|---|---|
| S4.1 | README.md, de una página | qué es, para quién, cómo compilar, mapa, límites honestos, enlace a la guía |
| S4.2 | docs/GUIA.md | la teoría en el orden del seminario; cada resultado con sus cuatro capas. Sustituye a ANALISIS.md |
| S4.3 | docs/NOTACION.md | notación de BB ↔ notas ↔ Lean; glosario español-inglés (gavilla = sheaf, …) |
| S4.4 | docs/figuras/ | Γ̄ de `res`, `xn` y `tn` generadas desde el oráculo con Graphviz, nunca a mano |
| S4.5 | docs/historia/ | aquí se archivan ANALISIS, PLAN, PLAN_REVISION, REVISION_LOG, CAMBIOS y esta auditoría |
| S4.6 | docs/INSTALAR.md | elan y la caché de Mathlib; espacio y tiempo medidos en esta máquina; notas para WSL |

## S5. El kit del seminario

**Temario propuesto (D3):**

| Sesión | Tema | Módulos | Lectura | Ejercicio estrella |
|---|---|---|---|---|
| 1 | ¿Qué sabe cada capa? XOR con ruido, todavía sin topos | Examples | BB §1.1–1.2 | estados de cada capa de `xn`, a mano y en Lean |
| 2 | Del grafo al sitio: forks, el poset X, el Thm 1.2 y sus imprecisiones | Site, Errata | BB §1.3–1.5 | Γ̄ de un bloque residual con `ofEdges` y `decide` |
| 3 | El topos de la red: Sh(C,J) ≃ PSh(X) ≃ Sh(X); `J` generada por los forks | Site, NetGeneration, Generation | BB §1.5; C–L III.1 | valores de verdad de un poset de tres puntos |
| 4 | El funcionamiento: pasos locales; las secciones son los pasos hacia adelante; la tang no es el límite | Functioning, Gluing, Star | BB §1.3 | otra red donde la tang no sea el límite |
| 5 | Lo que una capa sabe: estados, medibilidad, la pregavilla de álgebras booleanas, el pegado | Data, Logic, Gluing | — | `decided_of_coarsening` con k-medias |
| 6 | Lógica interna: subobjetos; ∃ mezclado = indecisión; doble negación; la sombra clásica | Internal, DoubleNeg | BB §1.5; Caicedo | tercero excluido en un poset cualquiera |
| 7 | Información: entropía, cociclo, desigualdad de procesamiento de datos; el puente entre decidir e información completa | Entropy → Bridge | Baudot–Bennequin 2015; Vigneaux §1 | contraejemplo del recíproco sin soporte completo |
| 8 | Simetría: CNN = convolución, # parámetros = # órbitas, redes equivariantes | Invariance, Symmetry | BB §2.1–2.2 | parámetros de una capa equivariante a rotaciones |
| 9 | Aprender a decidir: Lema 1.1, suavidad, la pérdida cuyo signo decide | Backprop, Trainable, Learning, QLL | Flinkow et al. §3 | el umbral de p para una red concreta |
| 10 | Lo que no sabemos: problemas abiertos y proyectos | — | — | escoger un proyecto |

**Entregables por sesión:**
* notas de 5 a 8 páginas, con las cuatro capas por resultado;
* un archivo de demostración en `Seminario/`;
* ejercicios con `sorry` y sus soluciones, que compilan en la verificación;
* preguntas de discusión;
* el recuadro **"lo que no hay que decir"**, con las trampas que señaló la auditoría.

**Infraestructura:**
* `Seminario` es una biblioteca de Lean aparte, fuera del objetivo por defecto: los `sorry` de los ejercicios no
  afectan a build.sh. Las soluciones compilan dentro de verify.sh.
* Laboratorio en Python sobre `scripts/oracle.py`, para las sesiones 1, 5 y 7, con redes pequeñas y datos reales,
  nunca inventados (H-10).

**Orden:** primero las sesiones 1–4 completas, que son el núcleo y validan el formato. Las demás quedan con
esqueleto y se completan durante el seminario.

**Punto de control:** apruebas el formato con la sesión 1 terminada antes de escribir las otras.

## S6. Ensayo general y cierre

1. Clonar el repositorio en limpio y correr verify.sh completo con mutación; registrar el tiempo.
2. Ensayo como participante: seguir docs/INSTALAR.md y la sesión 1 desde cero. Anotar cada fricción y corregirla.
   Esto requiere a una persona: tú o un colega.
3. Auditoría de cierre: cada hallazgo de docs/historia/AUDITORIA_FINAL.md queda corregido o justificado por escrito.
4. Tag `seminario-v1`. El push y la publicación, **sólo con tu OK** (D4).

## Definición de "listo para el seminario" (criterio de parada)

- [ ] Ningún hallazgo CRÍTICO abierto; los MAYOR, corregidos o justificados por escrito.
- [ ] Cada afirmación del README, de la GUÍA y de las notas apunta a un teorema cuyo enunciado dice eso (tabla
      revisada a mano; check_names en verde).
- [ ] verify.sh en verde en un clon limpio; mutación ≥ 95 %; oráculo en verde.
- [ ] Sesiones 1–4 completas, con soluciones que compilan; sesiones 5–10 con esqueleto.
- [ ] Instalación probada desde cero y documentada.
- [ ] Figuras generadas por script; glosario español-inglés.

"Perfecto" no es un criterio de parada; esta lista sí. Lo que no esté en ella no bloquea la primera sesión.

## Qué se destruye

| Pieza | Destino |
|---|---|
| El relato "recuperado por pegado" | se reescribe (S1.1) |
| `decidedFormula`, con su átomo arbitrario y átomos ≥ 0 | se reemplaza (S2.2) |
| Los titulares "clase no trivial", "new rate", "not needed" y "Thm 2.1" | se corrigen (S1.3, S1.5) |
| ANALISIS.md como documento vivo | se archiva; lo sustituye la GUÍA (S4) |
| PLAN.md (v2) | se archiva |
| `topos_ia` como "el teorema" | se presenta como mapa de resultados, no como un resultado |
| Los imports de `Learning` en `Bridge`, `Symmetry` y `Examples`; el import de `Examples` en `Star` | se cortan (S3.1, S3.2) |

## Riesgos

| Riesgo | Mitigación |
|---|---|
| Inestabilidad de la RAM (dos BSOD) | compilar con pocos hilos; un commit por tarea; respaldo de `.git` antes de S3.4 |
| D6 rompe muchos enunciados a la vez | rama propia; V1 con tabla de correspondencia; mutación y oráculo antes de fusionar |
| Que crezca el alcance (la mitad difícil de Vigneaux, los stacks) | quedan fuera por escrito y pasan a ser proyectos del seminario |
| Pulir sin fin | la definición de "listo" de arriba es el criterio de parada |

## Orden y esfuerzo

| Fase | Jornadas de trabajo | Quién |
|---|---|---|
| S0 | — | tú (D1–D8) |
| S1 | 1 | yo; tú revisas el relato |
| S2 | 1–2 | yo |
| S3 | 1–2 (con D6) | yo |
| S4 | 2 | yo; tú revisas la GUÍA |
| S5 | 3–4 (sesiones 1–4 completas) | yo; tú apruebas la sesión 1 |
| S6 | 1 | los dos (el ensayo requiere a una persona) |

**Total: unas 10 jornadas.** Los puntos de control son tuyos: después de S0, de S1 y de la sesión 1 de S5.
