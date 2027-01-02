/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node;

import com.google.common.collect.HashBasedTable;
import com.google.common.collect.ImmutableTable;
import moe.qingu.nickel.command.text.CommandNodeTextBuilder;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.text.IText;
import moe.qingu.nickel.text.PlainText;
import moe.qingu.nickel.text.builder.TextBuilder;
import org.apache.commons.lang3.StringUtils;
import org.apache.commons.lang3.tuple.Pair;
import org.apache.commons.lang3.tuple.Triple;

import javax.annotation.Nonnull;

import java.util.Arrays;
import java.util.List;
import java.util.Optional;
import java.util.stream.Stream;

import static moe.qingu.nickel.text.Texts.plain;

/**
 * @author QiguaiAAAA
 */
@Deprecated
public interface IDocumentaryNode<S,B> extends ICommandNode<S,B>{
    String REQUIRED_FORMAT_BEGIN = "<";
    String REQUIRED_FORMAT_END = ">";
    String OPTIONAL_FORMAT_BEGIN = "[";
    String OPTIONAL_FORMAT_END = "]";
    String SKIPPABLE_FORMAT_END = "]?";
    String PARA_SPLIT = ":";
    String CYCLE_SIGN = ":";
    String CHOICES_SPLIT = "|";
    String REQUIRED_FORMAT = "<%s>";

    ImmutableTable<OptionalMode, Boolean, PlainText> BEGIN_TABLE = Optional.of(Arrays.stream(OptionalMode.values())
            .map(m -> Pair.of(m, m.isOptional()?OPTIONAL_FORMAT_BEGIN:REQUIRED_FORMAT_BEGIN))
            .flatMap(pair -> Stream.of(
                    Triple.of(pair.getLeft(), Boolean.TRUE, plain(pair.getRight() + CYCLE_SIGN).toImmutable()),
                    Triple.of(pair.getLeft(), Boolean.FALSE, plain(pair.getRight()).toImmutable())))
            .collect(HashBasedTable::<OptionalMode, Boolean, PlainText>create,
                    (map, triple) ->
                            map.put(triple.getLeft(), triple.getMiddle(), triple.getRight()),
                    (a, b) -> {}))
            .map(ImmutableTable::copyOf)
            .orElseThrow(RuntimeException::new);
    ImmutableTable<OptionalMode, Boolean, PlainText> END_TABLE = Optional.of(Arrays.stream(OptionalMode.values())
            .map(m -> Pair.of(m, m == OptionalMode.REQUIRED ? REQUIRED_FORMAT_END:
                    m == OptionalMode.OPTIONAL? OPTIONAL_FORMAT_END: SKIPPABLE_FORMAT_END))
            .flatMap(pair -> Stream.of(
                    Triple.of(pair.getLeft(), Boolean.TRUE, plain(CYCLE_SIGN + pair.getRight()).toImmutable()),
                    Triple.of(pair.getLeft(), Boolean.FALSE, plain(pair.getRight()).toImmutable())))
            .collect(HashBasedTable::<OptionalMode, Boolean, PlainText>create,
                    (map, triple) ->
                            map.put(triple.getLeft(), triple.getMiddle(), triple.getRight()),
                    (a, b)-> {}))
            .map(ImmutableTable::copyOf)
            .orElseThrow(RuntimeException::new);

    @Nonnull
    @Deprecated
    IText getDocument();

    @Nonnull
    static CommandNodeTextBuilder formatAsParameter(final @Nonnull TextBuilder<?> name,
                                            final @Nonnull TextBuilder<?> type,
                                            final @Nonnull OptionalMode mode){
        return formatAsNode(name.append(PARA_SPLIT).append(type), mode, false);
    }

    @Nonnull
    static CommandNodeTextBuilder formatAsNode(final @Nonnull TextBuilder<?> core,
                                       final @Nonnull OptionalMode mode,
                                       final boolean cycle){
        return new CommandNodeTextBuilder()
                .mode(mode)
                .cycle(cycle)
                .core(core);
    }

    @Nonnull
    static CommandNodeTextBuilder formatAsRouter(final @Nonnull List<TextBuilder<?>> choices,
                                         final @Nonnull OptionalMode mode,
                                         final boolean cycle){
        final TextBuilder<?> core = plain(StringUtils.EMPTY);
        boolean split = false;
        for(final TextBuilder<?> t: choices){
            if(split) core.append(CHOICES_SPLIT);
            core.append(t);
            split = true;
        }
        return formatAsNode(core, mode, cycle);
    }
}
