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

package moe.qingu.nickel.command.node.parameter.generic;

import it.unimi.dsi.fastutil.objects.Object2ReferenceMap;
import it.unimi.dsi.fastutil.objects.Object2ReferenceOpenHashMap;
import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.syntax.NickelSyntaxException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.parameter.TokenizeParameterNode;
import moe.qingu.nickel.command.suggestor.DirectSuggestor;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.reader.InputReader;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.Arrays;
import java.util.Map;
import java.util.Objects;

/**
 * @author QGMoe
 */
public final class EnumNode<T extends Enum<T>,S,B> extends TokenizeParameterNode.Single<T,S,B> {
    private final @Nonnull Class<T> t;
    private final @Nullable String typeTranslationKey;
    private final @Nonnull Object2ReferenceMap<String, T> maps;

    public EnumNode(@Nonnull final String name,
                    @Nonnull final Class<T> cls,
                    @Nonnull final OptionalMode optional,
                    @Nullable final ICommandNode<? super S,? super B> child,
                    @Nullable final String localizedName,
                    @Nullable final String comment,
                    @Nullable final String typeTranslationKey,
                    @Nullable final Map<String, T> maps) {
        super(name, optional, child, localizedName, comment);
        this.t = cls;
        this.typeTranslationKey = typeTranslationKey;
        this.maps = maps == null? new Object2ReferenceOpenHashMap<>(): new Object2ReferenceOpenHashMap<>(maps);
        setSuggestProvider(DirectSuggestor.of(Arrays.stream(cls.getEnumConstants()).map(Objects::toString)));
        Arrays.stream(cls.getEnumConstants()).forEach(e -> this.maps.put(e.toString(), e));
    }

    @Nonnull
    @Override
    public T parse(@Nonnull final String token, @Nonnull final CommandContext<? extends S> context) throws NickelException {
        final @Nullable T res = maps.get(token);
        if(res != null) return res;
        throw new NickelSyntaxException(currentBranch,this);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        final String token = input.readToken();
        if(input.canRead()) return maps.containsKey(token)? ClaimResult.YES : ClaimResult.NO;
        else for(final String e: maps.keySet()) if(e.startsWith(token)) return ClaimResult.MAYBE;
        return ClaimResult.NO;
    }

    @Nonnull
    @Override
    public Class<T> getTypeClass() {
        return t;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return typeTranslationKey == null?t.getSimpleName():typeTranslationKey;
    }
}
